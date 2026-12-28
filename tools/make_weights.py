# Working program that found weights-32.txt. Needs numpy and highspy, and row.cpp and oracle.cpp compiled in the same folder (g++ -O3 -fopenmp).
# python make_weights.py 16 60 4 ; python make_weights.py 32 600 4 i16.npz 6 ; python save_weights.py i32.npz weights-32.txt
# best weights on an M^3 grid: LP; the oracle looks for bad planes by sampling and local search and pricing of block classes
import numpy as np,sys,time,subprocess,itertools,os,highspy
M=int(sys.argv[1]);TL=float(sys.argv[2]);th=sys.argv[3];src=sys.argv[4] if len(sys.argv)>4 else '';cap=float(sys.argv[5]) if len(sys.argv)>5 else 1e3
T=time.time();H=(M+1)//2;C=[(i,j,k) for i in range(H) for j in range(i,H) for k in range(j,H)];nc=len(C);ix={c:n for n,c in enumerate(C)}
G=np.stack(np.meshgrid(*[np.arange(M)]*3,indexing='ij'),-1).reshape(-1,3);F=np.sort(np.minimum(G,M-1-G),axis=1)
lut=np.full((H,H,H),-1);
for c,n in ix.items(): lut[c]=n
cl=lut[F[:,0],F[:,1],F[:,2]];vol=np.bincount(cl,minlength=nc)/M**3
env=dict(os.environ,OMP_NUM_THREADS=th)
def run(cmd,data,cols,count=None):
    out=subprocess.run(cmd,input=data,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=env,check=True).stdout
    if not out or len(out)%(8*cols) or (count is not None and len(out)!=8*cols*count): sys.exit(f'{cmd[0]}: wrong number of bytes')
    return np.frombuffer(out).reshape(-1,cols)
def rows(P): return run(['./row',str(M)],np.ascontiguousarray(P,dtype=float).tobytes(),nc,len(P))
def oracle(f,na,nt,seed,K): return run(['./oracle',str(M),str(na),str(nt),str(seed),str(K)],f[cl].tobytes(),4)
S=np.zeros((0,3));
if src:
    z=np.load(src);S=z['P'];M0=int(z['M']);f0=z['f'];H0=(M0+1)//2;C0=np.array([(i,j,k) for i in range(H0) for j in range(i,H0) for k in range(j,H0)]);S0=(C0[f0>1e-3]+.5)/M0
    d=np.abs(((np.array(C)+.5)/M)[:,None,:]-S0[None]).max(2).min(1);use=d<=.5/M0+.5/M+1e-9
else: use=np.ones(nc,bool)
rng=np.random.default_rng(1);n=4000 if not len(S) else 1000;a=np.sort(rng.random((n,2)),axis=1);P=np.vstack([S,np.c_[a,rng.random(n)*(1+a.sum(1))/2],[(0,0,t) for t in np.linspace(.003,.5,60)],[(1,1,t) for t in np.linspace(.01,1.5,60)],[(0,1,t) for t in np.linspace(.01,1,60)]])
A=rows(P);best=0;fin=None;na,nt=(40,80) if M<40 else (32,80);tol=float(sys.argv[6]) if len(sys.argv)>6 else 1e-5
h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',int(th));h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off');h.setOptionValue('ipm_optimality_tolerance',1e-5)
def build(rowsel):
    lp=highspy.HighsLp();u=np.where(use)[0];sub=A[rowsel][:,u];lp.num_col_=len(u);lp.num_row_=len(rowsel);lp.col_cost_=-vol[u]*1e3;lp.col_lower_=np.zeros(len(u));lp.col_upper_=np.full(len(u),cap);lp.row_lower_=np.full(len(rowsel),-highspy.kHighsInf);lp.row_upper_=np.ones(len(rowsel))
    nz=sub>1e-13;lp.a_matrix_.format_=highspy.MatrixFormat.kRowwise;lp.a_matrix_.start_=np.r_[0,np.cumsum(nz.sum(1))];lp.a_matrix_.index_=np.nonzero(nz)[1];lp.a_matrix_.value_=sub[nz];h.passModel(lp);return u

if src and M%M0==0 and M>M0:
    CC=np.array(C)*M0//M;l0=np.full((H0,)*3,-1);l0[C0[:,0],C0[:,1],C0[:,2]]=np.arange(len(C0));fin=f0[l0[CC[:,0],CC[:,1],CC[:,2]]].copy();best=float(z['val'])*.99999
if src and M0==M: fin=f0.copy();best=float(z['val'])*.99999
work=np.arange(len(P)) if len(S) else np.arange(0,len(P),4);it=0;hist=[];seed=0;gap=1
while time.time()-T<TL and gap>tol:
    u=build(work);h.run();it+=1;s=h.getSolution()
    if h.getModelStatus() not in (highspy.HighsModelStatus.kOptimal,highspy.HighsModelStatus.kUnknown): print('status',h.getModelStatus());h.clearSolver();continue
    f=np.zeros(nc);f[u]=np.maximum(np.array(s.col_value),0);y=-np.array(s.row_dual)/1e3;lp=vol@f
    rc=vol-y@A[work];new=np.where((rc>1e-9)&~use)[0]
    if len(new): use[new[np.argsort(-rc[new])[:300]]]=True
    v=A@f;act=work[v[work]>1-(.04 if it>3 else .1)];viol=np.where(v>1+1e-6)[0];viol=viol[np.argsort(-v[viol])[:400]];w=v.max()
    seed+=1;K=5000
    al=[.5,.2,1.0,.35][it%4];m=f if fin is None else al*f+(1-al)*fin
    o=oracle(m,na,nt,seed,K);wm=max(o[:,3].max(),(A@m).max());vm=vol@m/wm
    if vm>best: fin=m/wm;best=vm;np.savez(f'i{M}.npz',M=M,f=fin,P=P[act],val=best)
    w=wm;o=o[o[:,3]>1+1e-6]
    o=o[np.argsort(-o[:,3])];_,fi=np.unique(np.round(o[:,:3]*[60,60,60]),axis=0,return_index=True);q=o[np.sort(fi)][:700,:3];
    pass
    val=vm;gap=(lp-best)+ (1 if len(new) else 0);print(M,it,round(time.time()-T),round(lp,5),round(val,5),int(use.sum()),len(work),file=sys.stderr,flush=True);hist.append((round(lp,5),round(val,5),int(use.sum()),len(work)))
    if len(q): A=np.vstack([A,rows(q)]);work=np.unique(np.r_[act,viol,np.arange(len(P),len(P)+len(q))]);P=np.vstack([P,q])
    else: work=np.unique(np.r_[act,viol])
    if it%12==0: np.savez(f'c{M}.npz',M=M,f=fin,P=P[act],val=best)
    if len(P)>25000: keep=np.unique(np.r_[work]);P=P[keep];A=A[keep];work=np.arange(len(P))
print('M',M,'best',round(best,6),'it',it,'classes',nc,hist[::max(1,len(hist)//4)][-4:],hist[-1],round(time.time()-T),flush=True)
