"""Independent exact all-shore oracle and adversarial Type-M regression."""
import random
import verify as v
import original
def explicit():
    b={'E':[[0,1,10]],'D':[],'A':[],'M':[{'r':2,'T':[[2],[4]],'S':[[3],[5]],'F':[[[0,2,1]],[[3,4,10]],[[5,1,10]]],'B':[[[3,2,10]],[[5,4,1]]]}]}
    return 1,[[0],[1]],{(0,1):b},6
def oracle(n, arcs):
    cs=[]
    for m in range(1,(1<<n)-1):
        if any(m>>b&1 and not(m>>a&1) for a,b,_ in arcs):continue
        cut=[i for i,(a,b,_) in enumerate(arcs) if m>>a&1 and not(m>>b&1)]
        if cut: cs.append(cut)
    return min(sum(arcs[i][2] for i in cut) for cut in cs),cs
def check(m,X,blocks,n):
    arcs=v.collect_arcs_dag(blocks)
    tau,cs=oracle(n,arcs)
    assert v.eval_2term_dag(m,X,blocks)['tau']==tau,(m,X,blocks,tau)
    if tau:
        checktau,layers=v.verify_full_packing_dag(m,X,blocks,n,use_bf=False)
        assert checktau==tau
        if tau==1: layers=[arcs]
        for layer in layers:
            assert all(sum(layer[i][2] for i in cut)>=1 for cut in cs)
        assert all(sum(layer[i][2] for layer in layers)==w for i,(_,_,w) in enumerate(arcs))
    return tau,len(cs)
def main():
    m,X,b,n=explicit()
    assert original.eval_2term_dag(m,X,b)['tau']==11
    assert check(m,X,b,n)[0]==2
    rng=random.Random(381);cases=0;cuts=0;dijoins=0;neg=0
    for _ in range(1800):
        m=rng.randint(1,4)
        X=[];cur=0
        for i in range(m+1):
            t=rng.randint(1,2);X.append(list(range(cur,cur+t)));cur+=t
        edges={(i,i+1) for i in range(m)}
        if m>=3 and rng.random()<.5:
            edges={(0,1),(0,2),(1,3),(2,3)}|{(i,i+1) for i in range(3,m)}
        edges|={(i,j) for i in range(m) for j in range(i+2,m+1) if rng.random()<.15}
        vid=[cur];blocks={}
        for i,j in sorted(edges):
            blocks[(i,j)]=v.make_hybrid_block(rng,X[i],X[j],vid,allow_D=True,allow_A=True,allow_M=True,p_A=.25,p_M=.3,w_max=4)
        if vid[0]>15:continue
        tau,c=check(m,X,blocks,vid[0]); cases+=1; cuts+=c;dijoins+=tau;neg+=v.eval_2term_dag(m,X,blocks)['has_neg_phi']
    print('regression: old 11 vs exact 2; corrected model passes')
    print('independent',cases,'instances',cuts,'dicut shores',dijoins,'dijoins',neg,'negative flow cases')
if __name__=='__main__':main()
