import numpy as np,sys
z=np.load(sys.argv[1]);M=int(z['M']);f=z['f'];H=(M+1)//2;lut=np.zeros((H,)*3,int)
for n,c in enumerate((i,j,k) for i in range(H) for j in range(i,H) for k in range(j,H)): lut[c]=n
G=np.stack(np.meshgrid(*[np.arange(M)]*3,indexing='ij'),-1).reshape(-1,3);F=np.sort(np.minimum(G,M-1-G),axis=1)
f=np.where(f<2e-3,0,f);w=np.round(f[lut[F[:,0],F[:,1],F[:,2]]]*2**20).astype(int)
open(sys.argv[2],'w').write(f'{M}\n'+'\n'.join(' '.join(map(str,r)) for r in w.reshape(M*M,M))+'\n');print(M,float(z['val']),w.max()/2**20)
