MATHEMATICS="\nfrom fractions import Fraction as F\nfrom functools import lru_cache\nE=5*10**7; Q=F(\"4.69\"); G=F(251,250)\nB=F(\".011892072\"); C=F(\".002714418\"); J=F(\".109050774\"); eta=F(\".001517\")\nm0=F(E**3,15); m4=F(E**4,100); Pi=F(355,113); Pl=F(333,106)\nassert E*B**4>=1 and E*C**3>1 and E*J**8>=1\nother=6*Q/E+B*B\nassert 5*(1-other)>Q and (Q/5)**5*120<4**4\np=F(\".43635\"); assert other+4*J<p\ndef a5(p):return ((Q-4*(1-p))/5)**5*120/(24*(1-p))\nfor v,p1 in [(\".70225\",\".0084932\"),(\".13385\",\".0017338\"),(\".12742\",\".0016573\")]:\n    k=F(v); p1=F(p1)\n    assert a5(p)<k**4 and other+k*B<p1\n    p=p1\nassert ((4*(1-p)/Q)*(1-F(1,E)))**4/24>F(\".01\")\nassert a5(p)<F(\".12734\")**4\nalpha=(6*Q+100)/E\nassert alpha+F(\".12734\")*B<eta\n\nrem=eta/(1-eta); mesh=4*Pi/m4/(1-eta)\nrel=F(\".001843\"); rel2=rem+mesh\nassert (rel-mesh)**2>rem**2*(1+(2/Pl)**2)\nassert rel>rem*(1+2/(3*Pl))+mesh\nassert F(\".875\")*rel<F(\".001613\") and F(\".875\")*rel2<F(\".001330\")\nr=F(\".95\")\nassert F(\".478\")**4>1-r+rel\nassert r*F(7,11)-(1-r+rel)>((1+F(\".478\"))/2)**2\nassert (4*G*(1-eta))**4>r*F(\"4.06\")**4\n\nlam=F(\".69\"); eSmall=F(\".000032\")\n# m>=.01 e^4, N>=(1-eta)m, and d|\\partial F|>=4N.\n# Ranks at most two have cardinality <= e(e+1)/2.\nassert (1+F(1,E))/2*B**3<eSmall*lam*4*(1-eta)/100\nassert lam*B<F(\".011\")\nassert Q/(1-eta)<5\nT=F(\"1.05005\")\nassert (G/T)**4>F(\".835\")\n\n@lru_cache(None)\ndef cbrt(x,G=10**9):\n    assert x>0\n    A=x.numerator*G**3\n    threshold=(A+x.denominator-1)//x.denominator\n    lo,hi=0,128*G\n    while hi**3<threshold:hi*=2\n    while hi-lo>1:\n        y=(lo+hi)//2\n        if y**3>=threshold:hi=y\n        else:lo=y\n    assert (hi-1)**3<threshold<=hi**3\n    return F(hi,G)\n\n# The entire lower interval is the already verified all-rank strip at this E.\nfrom functools import lru_cache\nQ0=F(\"4.685\"); Split=Q0\nTw=F(\"1.07905\"); R=F(\".749\"); NU=F(\"4.48\")\nassert (G/Tw)**4>R\nqmesh=F(2,m4); amesh=F(10,m4)\ndef shelf0(d):\n    return 5*d-min(d,F(1,3))+4*alpha+eta+amesh\ndef chi0(q,S,nu):\n    return min(q*B/lam**3,S**4*B/(lam*(1-eSmall)*nu)**3)\ndef deep0(z,g,S):\n    h=z-eta-g-qmesh\n    return g if h<=0 else min(g,C*cbrt(S**4/h))\nweak=[]\nfor i in range(4685,4690):\n    q,qh=F(i,1000),F(i+1,1000)\n    D=qh-4;b=(q-4)/3;gam=lam*qh*B\n    S=shelf0(D)\n    Br=5-qh+b;Lr=F(16,3)-qh+4*b/3\n    assert Br<Lr<=1\n    sub=min(S,qh-3*Br-Lr+4*eta+amesh)\n    mixed=S**2*sub**2*B/(lam*(1-eSmall)*F(\"4.06\"))**3\n    loss=min(chi0(qh,S,F(\"4.06\")),mixed)+gam+deep0(b,gam,S)+3*alpha+eta+amesh\n    t=((qh+8)/3+loss)/(4*(1-alpha))\n    assert t<Tw\n    weak.append((loss,t,q,qh,F(2)*(q-4)/3-loss))\nrw=F(\".9697\")\nRH=F(\".884\")\nassert rw**4>RH\nassert 4*G*(1-alpha)/rw+min(q[4] for q in weak if q[2]>=Split)>NU\nprint('true weak scalar loss, t, q interval',list(map(float,max(weak))),flush=True)\n\n# Actual y/Y interval quotas. For k=4 a cap on the width is independent\n# of where the true y interval starts; for k<4 use only the true lower bound.\ndef bm(p,k):\n    if k==4:return p**4\n    if k==3:return p**3*(4-3*p)\n    if k==2:return p*p*(6-8*p+3*p*p)\n    return 1-(1-p)**4\n@lru_cache(None)\ndef pcap(d,a,w=None,rr=R):\n    # Same four outward genuine binomial caps, on one common integer mesh.\n    # Avoid repeated Fraction exponentiation during the monotone search.\n    N=2**22\n    N2,N4=N*N,N**4\n    top=N\n    def numerator(m,k):\n        if k==4:return m**4\n        if k==3:return m**3*(4*N-3*m)\n        if k==2:return m*m*(6*N2-8*N*m+3*m*m)\n        return N4-(N-m)**4\n    for k in (4,3,2,1):\n        off=max(F(0),1-max(F(0),k*a-d))\n        if k==4 and w is not None:off=min(off,4*w)\n        cap=1-rr+rr*min(F(1),(off+qmesh)/(1-eta))\n        target=cap.numerator*N4//cap.denominator\n        if numerator(top,k)<=target:continue\n        bot=0\n        while top-bot>1:\n           mid=(bot+top)//2\n           if numerator(mid,k)>target:top=mid\n           else:bot=mid\n    return F(top,N)\n\ndef cut(d,z):return (max(F(0),(d-z)/3),max(F(0),(d-2*z)/3))\nfrom math import factorial\npi=F(3141592653589793238,10**18)\ndef arct(a):\n    return sum((-1)**k*F(1,a**(2*k+1)*(2*k+1)) for k in range(28))\nassert abs(pi-16*arct(5)+4*arct(239))+F(16,5**57*57)+F(4,239**57*57)<F(1,10**18)\neT=F(1,10**9)\n@lru_cache(None)\ndef trig(cen,u):\n    x=pi*((2*(u-cen)+1)%2-1)\n    assert abs(x)<4\n    D=10**14; W=10**16\n    xq=round(D*x);m=xq*xq\n    assert abs(xq)<=4*D\n    # Integer fixed-point alternating Taylor recursion. The first rounding\n    # costs <1/W. For cos the second factor is <=4/3 and all later <=8/15;\n    # for sin the second is <=4/5 and all later <=8/21.\n    # Every term error is <=3/W, and |x-xq/D|<=1/(2D).\n    # Including 22 terms and the alternating remainder costs <1e-12.\n    sc=cc=W\n    ss=st=xq*(W//D)\n    for k in range(1,22):\n        cc=-(cc*m)//(D*D*(2*k-1)*(2*k))\n        st=-(st*m)//(D*D*(2*k)*(2*k+1))\n        sc+=cc;ss+=st\n    assert F(4)**44/factorial(44)<F(1,10**20)\n    assert F(66,W)+F(1,2*D)+F(1,10**20)<F(1,10**12)\n    return F(ss,W),F(sc,W)\n@lru_cache(None)\ndef integral(cen,l):\n    assert 0<=l<=Q-4\n    return l+(trig(cen,l)[0]-trig(cen,F(0))[0])/(2*pi)-eT\n@lru_cache(None)\ndef top(cen,l,h):\n    assert l<=h and 0<=l<=h<=Q-4 and max(abs(l-cen),abs(h-cen))<F(1,2)\n    if l<=cen<=h:return F(2)\n    return min(F(2),1+max(trig(cen,l)[1],trig(cen,h)[1])+eT)\n@lru_cache(None)\ndef bottom(cen,v):\n    if v+cen>=F(1,2):return F(0)\n    return max(F(0),1+trig(cen,-v)[1]-eT)\n\n# Coupled same-density even root. The lower t for a given live rho is\n# max(T,G*rho^(-1/4)), before the comparison optimizes over rho.\nrs=(G/T)**4; Tg=F(\"1.081\")\ndef rz(r,t,x):\n    return x**4-r*(t-1)-(1-r*t)*x-r*rel2\nD2=F(\".583\")\nassert R<rs<RH and R*Tg**4>G**4 and Tw<Tg\nassert rz(rs,T,D2)>0 and rz(RH,T,F(1,2))<0\nassert R>rel and Tg-1-Tg/2+rel2<0\nq0=4*F(1,2)**3-1+R*T\nassert q0>0\nder=RH*F(1,2)/q0\nbudget=Q-4*(1-alpha)*T\nassert budget*der<4*(1-alpha)\n# On the shadow-saturated branch t=G*rho^(-1/4), x' is negative,\n# and |x'|<=1/q0. The entire height product instead increases to rs.\nassert F(3,4)*Tg/2+rel2<1 and budget/q0<(1-alpha)*T/rs*(F(3,2)-F(\".05\"))\n# Minimize the analogous lower absolute budget on the same shadow-saturated\n# curve. This derivative uses a capped valid H lower, never its unproved upper.\nHCAP=F(\".77\")\nassert 4*(1-alpha)>HCAP*der/F(9,4)\nassert (1-alpha)*T/rs>HCAP/(q0*F(9,4))\nNU2=F(\"4.680\")\nassert NU<NU2 and HCAP>(NU2-4*(1-alpha)*T)*(1+D2)\n@lru_cache(None)\ndef powerceil(x,k,n=26):\n    assert 0<=x<=2**k and n>=1\n    S=2**(n-1)\n    A=x.numerator*S**k\n    threshold=(A+x.denominator-1)//x.denominator\n    lo,hi=0,2*S\n    while hi-lo>1:\n        y=(lo+hi)//2\n        if y**k>=threshold:hi=y\n        else:lo=y\n    return F(hi,S)\n\n@lru_cache(None)\ndef band_control(l,h):\n    r=max(l,min(h,rs))\n    low=max(T,powerceil(G**4/r,4)-F(2,2**26))\n    a,b=F(0),F(1)\n    for _ in range(26):\n        q=(a+b)/2\n        if rz(r,low,q)>0:b=q\n        else:a=q\n    return low,b\n\n@lru_cache(None)\ndef union_mass(dl,dh,vl,vh,zl,rr):\n    # If all four labels lie in one prefix's two distinct charge windows,\n    # the accepted offset lies in one of five real slabs. No independent slots.\n    pieces=[]\n    for j in range(5):\n        lo=min((d+8*vl)/3+j*(1-d) for d in (dl,dh))\n        hi=max((d+12*vh-4*zl)/3+j*(1-d) for d in (dl,dh))\n        lo,hi=max(F(0),lo),min(F(1),hi)\n        if lo<=hi:pieces.append((lo,hi))\n    e=F(0);last=F(0)\n    for lo,hi in sorted(pieces):\n        if hi>=last:e+=hi-max(lo,last);last=hi\n    cap=1-rr+rr*min(F(1),(e+len(pieces)*qmesh)/(1-eta))\n    return min(F(1),powerceil(cap,4))\n\ndef tail_cost(rows,dl,dh,zl,zh,gamma,S,rr):\n    running_max=F(0)\n    total=F(0)\n    for v,score in rows:\n        if score>running_max:\n            x=max(F(0),v-zh)\n            p=pcap(dh,zl,x,rr) if zl>dh/3 else F(1)\n            h=x-eta-gamma*p-qmesh\n            mass=gamma if h<=0 else min(gamma,C*cbrt(S**4/h))\n            total+=(score-running_max)*mass\n            running_max=score\n    return total\n\n@lru_cache(None)\ndef collision_cost(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,S,firstmax):\n    # One shared count ledger for the two physically translated windows.\n    dl,dh=ql-4,qh-4\n    assert sh<1-dh\n    S0=shelf0(dh)\n    Sb=S0-max(F(0),sl-eta-amesh)\n    coeff=B/(lam*(1-eSmall)*nu)**3\n    K=firstmax*4*coeff*S0**3\n    f2=top(cen,F(0),sh)\n    rows=[]\n    for j in range(48):\n        vl=zl+(dh-zl)*j/48; vh=zl+(dh-zl)*(j+1)/48\n        a=(dl+2*vl)/3;w=max(F(0),(vh-zl)/3)\n        pp=pcap(dh,a,w,rr)\n        # Direct minimum for y in the shelf-shifted interval.\n        bb=min((d+2*vl)/3+1-d for d in (dl,dh))\n        qq=pcap(dh,bb,w,rr)\n        total=union_mass(dl,dh,vl,vh,zl,rr)\n        if K<=f2:\n            p=min(pp,total);q=min(qq,total-p)\n        else:\n            q=min(qq,total);p=min(pp,total-q)\n        credit=bottom(cen,vh)*(1-pcap(dh,vl,None,rr))\n        rows.append((vl,f2*p+K*q-credit))\n    return firstmax*coeff*Sb**4+tail_cost(rows,dl,dh,zl,zh,gamma,S,rr)\n\n\ndef union_outer(boxes,dl,dh,rr):\n    # Every unordered pattern of four memberships in the enclosing windows.\n    if not boxes:return F(0)\n    def patterns(n,j=0,a=F(0),b=F(0)):\n        if j==len(boxes)-1:\n            ll,hh=boxes[j]\n            yield (max(F(0),a+n*ll-dh),min(F(1),b+n*hh-dl))\n        else:\n            ll,hh=boxes[j]\n            for i in range(n+1):yield from patterns(n-i,j+1,a+i*ll,b+i*hh)\n    spans=sorted({(l,h) for l,h in patterns(4) if l<=h})\n    e=end=F(0);k=0\n    for l,h in spans:\n        if h>=end:\n            e+=h-max(l,end);end=h;k+=1\n    f=1-rr+rr*min(F(1),(e+k*qmesh)/(1-eta))\n    return min(F(1),powerceil(f,4))\n\n@lru_cache(None)\ndef linked_three(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,th,S,firstmax):\n    assert th>0\n    dl,dh=ql-4,qh-4\n    assert sh<1-dh\n    S0=shelf0(dh); Sb=S0-max(F(0),sl-eta-amesh)\n    coeff=B/(lam*(1-eSmall)*nu)**3\n    K=firstmax*4*coeff*S0**3\n    F2=top(cen,F(0),sh);F3=top(cen,F(0),th)\n    dd=deep0(zl,gamma,S)\n    rows=[]\n    for i in range(48):\n        v0=zl+(dh-zl)*i/48; v1=zl+(dh-zl)*(i+1)/48\n        credit=bottom(cen,v1)*(1-pcap(dh,v0,None,rr))\n        # The large-parent class cannot be a type-2 OR shifted-shelf failure.\n        a3=max(v0,(dl+v0)/3,dl/3+zl/3);c3=v1+th\n        if a3<=c3:\n            large=F3*pcap(dh,a3,c3-a3,rr)-credit\n        else:large=F(0)\n        # Small class. The retained high (when present) is <=s2,max,\n        # both retained short costs <=u. This forces a separate higher onset.\n        a2=(dl+2*v0)/3;c2=v1+sh\n        a3=max(v0,(dl+v0)/3,dl-sh-th);c3=v1+th\n        a4=min((D+2*v0)/3+1-D for D in (dl,dh));c4=v1+sh+1-dl\n        first=[(a,b) for a,b in ((a2,c2),(a3,c3)) if a<=b]\n        last=[(a4,c4)] if a4<=c4 else []\n        pq=union_outer(first+last,dl,dh,rr)\n        a=sum(pcap(dh,u,v-u,rr) for u,v in first)\n        b=pcap(dh,a4,c4-a4,rr) if last else F(0)\n        fp=max(F2,F3) if len(first)==2 else (F2 if a2<=c2 else (F3 if a3<=c3 else F(0)))\n        if fp>=K:p=min(a,pq);q=min(b,pq-p)\n        else:q=min(b,pq);p=min(a,pq-q)\n        q0=fp*p+K*q-credit\n        if v1>2*zl:\n            extra=min(F2,F3)*pcap(dh,a3,c3-a3,rr) if a3<=c3 and a2<=c2 else F(0)\n            q0+=extra\n        rows.append((v0,max(large,q0)))\n    return firstmax*coeff*Sb**4+tail_cost(rows,dl,dh,zl,zh,gamma,S,rr)\n\n\n\ndef true_shifted_shell_cap(ql,qh,zl,zh,a,rr):\n    dl,dh=ql-4,qh-4\n    lo=5-qh+a+(dl+2*zl)/3\n    U=min(F(1),pcap(dh,lo,None,rr))\n    if rr<F(\".829\"):return U\n    hi=1+a+max(F(0),(dh-zl)/3)\n    lo-= (dh+F(1,2))/4\n    hi-= (dl+F(1,2))/4\n    assert 0<lo<=hi<F(2)\n    c=min(F(1),max(trig(F(0),lo/2)[1],trig(F(0),hi/2)[1])+eT)\n    L=F(\".785\") if rr>=F(\".835\") else F(\".780\")\n    if c<1:U=min(U,(1-L)/(1-c))\n    return U\n\n@lru_cache(None)\ndef forward_weight(ql,qh,b,zl,zh,cen,S,nu,firstmax,rr,gamma):\n    def shifted(a):\n        if a<=0:return S\n        b4=5-qh+a\n        l0=F(16,3)-qh+4*a/3\n        l2=max(F(0),(ql-4-zh)/3)\n        assert b4+l2<=l0<=1\n        tail=true_shifted_shell_cap(ql,qh,zl,zh,a,rr)\n        lo=3*b4+l0-4*eta-amesh+max(F(0),l2-eta-amesh-gamma*tail)\n        return min(S,qh-lo)\n    def product(u):\n        d=ql-4\n        return shifted(max(F(0),d-2*u))*shifted(max(F(0),(d-u)/2))*shifted(d/3)**2\n    # The no-tall failures are contained in the sum of four different nested\n    # cheap sets. Apply the exact heterogeneous Plunnecke theorem to the same\n    # seed and separately to the same early-anchor parent set.\n    full=chi0(qh,S,nu)\n    coeff=B/(lam*(1-eSmall)*nu)**3\n    total=min(full,coeff*product(zh),max(F(0),zh-b)+qmesh)\n    crude=firstmax*total\n    if zl<=b or b<cen:return crude\n    def fl(u):return 1+trig(cen,u)[1]-eT\n    def fu(u):return min(F(2),1+trig(cen,u)[1]+eT)\n    comp=fu(zl)*total\n    last=b\n    prev=qmesh\n    steps=32 if zh<=F('.325') else 16\n    for i in range(1,steps+1):\n        u=b+(zl-b)*i/steps\n        x=zl-u\n        H=x-(alpha if x<=5-qh else eta)-full-qmesh\n        Ns=product(u)\n        early=min(total,max(F(0),u-b)+qmesh,coeff*Ns)\n        if H>0:\n            early=min(early,Ns/(E*H**3))\n            # Disjoint actual strict seed plus the later parents both live\n            # in the allowed anchor. The true e^{-1/4} is monotone after\n            # scaling, so the full ratio is maximized at B.\n            miss=pcap(qh-4,zl,x,rr)\n            eta_seed=eSmall+F(1,10**10)\n            assert F(4,100)*lam*(1-eta)*E**2>10**10\n            Delta=lam*((1-eta_seed)*(1-F(1,E))*nu-qh*miss)\n            join=H+Delta*B\n            if join>0:early=min(early,Ns*B**4/join**3)\n\n        # Actual first-failure top offsets are a submeasure of the grid.\n        # Between two cumulative caps, a shorter interval can add only its\n        # normalized actual grid length. This is an independent score credit.\n        diff=max(F(0),early-prev-qmesh)\n        w=min(u-last,diff)\n        sine=max(F(0),min(trig(cen,last)[0],trig(cen,u)[0])-eT)\n        credit=2*Pl*sine*(diff*w-w*w/2)\n        comp+=max(F(0),fu(last)-fl(u))*early-credit\n        last=u\n        prev=early\n    return min(crude,comp)\n\ndef weighted(ql,qh,zl,zh,cen,absolute,small,rr=R,rhi=RH,use_joint=True,mode=\"normal\",Pmax=F(1),Pmin=F(0),Smax=F(1),Smin=F(0),depth_mode=\"plain\"):\n    dl,dh=ql-4,qh-4\n    zl=max(zl,dl/3);zh=min(zh,dh)\n    if zl>zh:return None\n    b=dl/3\n    sl,tl=cut(dl,zh);sh,th=cut(dh,zl)\n    def cap(d,a,w=None):return pcap(d,a,w,rr)\n    mandatory=integral(cen,zl)+integral(cen,sl)+integral(cen,tl)\n    gamma=lam*qh*B\n    shellgamma=min(gamma,4*Smax**3/rr)\n    S=shelf0(dh)\n    if sl>0:\n        ph=true_shifted_shell_cap(ql,qh,zl,zh,F(0),rr)\n        S-=max(F(0),sl-shellgamma*ph-eta-amesh)\n    nu=NU if absolute else NU2\n    firstmax=top(cen,b,zh)\n    chi=forward_weight(ql,qh,b,zl,zh,cen,S,nu,firstmax,rr,shellgamma)\n    H=mandatory-chi-6*alpha-amesh\n    if zh>5-qh:H-=2*eta\n    if absolute:\n        target=(NU2-4*(1-alpha)*T)*(1+D2)\n    elif mode==\"even-577\":\n        t0,x=band_control(rr,rhi)\n        lo=max(T,powerceil(G**4/rhi,4)-F(2,2**26))\n        target=min((qh-4*(1-alpha)*t0)*(1+x),(qh-4*(1-alpha)*lo)*F(\"1.562\"))\n    else:\n        t0,x=band_control(rr,rhi)\n        active=(mode==\"linked-window\" and F(\".110\")<=cen<=F(\".150\") and Pmin>=F(\".30\") and Smin>=F(\".16\"))\n        base=(F(\".0147\") if rr>=F(\".837\") else F(\".0142\") if rr>=F(\".835\") else F(\".0140\") if rr>=F(\".834\") else F(\".0123\"))\n        basem=(F(\".0140\") if rr>=F(\".837\") else F(\".0135\") if rr>=F(\".835\") else F(\".0134\") if rr>=F(\".834\") else F(\".0117\"))\n        delta=(base if Smin>=F(\".17\") else basem) if active else F(0)\n        sg=qh-4*(1-alpha)*t0\n        target=sg*(1+x-delta)+delta*gamma\n        if active and rr>=F(\".835\") and Smin>=F(\".17\") and Pmin>=F(\".53\"):\n            # Independent first-physical-mode arc cap forces the same high H\n            # to genuine width <=.04. The positive short kernel charges .005671.\n            target=min(target,sg*(1+x-F(\".030\"))+F(\".030\")*gamma+F(\".005671\"))\n        if active and Pmin>=F(\".53\"):\n            assert sh<=F(\".125\") and 2*sh+cen<F(1,2)\n            deltae=min(F(\".05\"),Smin*bottom(cen,2*sh))\n            assert deltae>delta\n            later=4*((1-Pmin)**3-Smin**3)/rr\n            target=min(target,sg*(1+x-deltae)+deltae*gamma+(deltae-delta)*later)\n    if sh>0:\n        pa=cap(dh,max(zl,min(b+2*zl/3,dl-sh-th)),sh)\n        pb=cap(dh,max(zl,b+zl/3),th) if th>0 else F(0)\n        p1=max(pa,pb)\n        f1=top(cen,F(0),sh);f2=top(cen,F(0),th)\n        early=max(F(0),f1*p1-bottom(cen,min(dh,2*zh))*(1-cap(dh,zl)))\n        pay=gamma*early\n        if th>0:\n            dd=deep0(zl,gamma,S)\n            p2=cap(dh,max(2*zl,b+4*zl/3),th)\n            d1=min(p1,cap(dh,2*zl,sh))\n            late=max(F(0),f1*d1+f2*p2-bottom(cen,dh)*(1-cap(dh,2*zl)))\n            dp=max(F(0),f1*d1-bottom(cen,dh)*(1-cap(dh,2*zl)))\n            separate=dd*max(F(0),dp-early)+min(dd*f2*p2,integral(cen,th)+2*eT+2*qmesh)\n            pay+=min(separate,dd*max(F(0),late-early))\n        if mode==\"linked-window\" and (Pmax<1 or Smax<1):\n            g1=min(gamma,4*Smax**3/rr)\n            gcap=min(Pmax,pcap(dh,zl,sh,rr))\n            pay=min(pay,integral(cen,tl)+g1*f1*gcap)\n        if mode==\"small-short\":\n            g0=min(gamma,4*F(\".17\")**3/rr)\n            m0=pcap(dh,zl,sh,rr)\n            pay=min(pay,integral(cen,tl)+g0*f1*m0)\n        if mode==\"linked-window\" and (Pmax<1 or Smax<1) and H-pay<=target+F(\".000001\"):\n            gamma_small=min(gamma,4*Smax**3/rr)\n            per=cost=F(0)\n            assert zl>sh\n            for i in range(48):\n                v0=zl+(dh-zl)*i/48;v1=zl+(dh-zl)*(i+1)/48\n                m=(dl+2*v0)/3;n=v1+sh\n                if m>n:continue\n                p=pcap(dh,m,n-m,rr)\n                cap0=Pmax if mode==\"linked-window\" else F(1)\n                if rr>=F(\".835\") and v0>=F(\".435\"):\n                    cap0=min(cap0,F(\".53\"))\n                s0=Smin\n                f=f1*min(p,cap0)-bottom(cen,v1)*max(s0,1-pcap(dh,v0,None,rr))\n                if f>per:\n                    x=max(F(0),v0-zh)\n                    ep=pcap(dh,zl,x,rr) if zl>dh/3 else F(1)\n                    den=x-eta-gamma*ep-qmesh\n                    mass=gamma_small if den<=0 else min(gamma_small,C*cbrt(S**4/den))\n                    cost+=(f-per)*mass\n                    per=f\n            pay=min(pay,integral(cen,tl)+cost)\n        if H-pay<=target+F(\".000001\"):\n            exc=[]\n            for j in range(48):\n                vl=zl+(dh-zl)*j/48;vh=zl+(dh-zl)*(j+1)/48\n                w=max(F(0),(vh-zl)/3)\n                p=cap(dh,(dl+2*vl)/3,w)\n                ee=f1*p-bottom(cen,vh)*(1-cap(dh,vl))\n                exc.append((vl,ee))\n            pay=min(pay,integral(cen,tl)+tail_cost(exc,dl,dh,zl,zh,gamma,S,rr))\n            if use_joint:\n                linked=collision_cost(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,S,firstmax)\n                pay=min(pay,integral(cen,tl)+linked-chi)\n                if th>0:\n                    linked=linked_three(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,th,S,firstmax)\n                    pay=min(pay,linked-chi)\n        H-=pay\n    if absolute:H=min(H,HCAP)\n    return H-target\n\ndef verify(absolute,l,r,qa=Q0,qb=Q,use_joint=True):\n    jobs=[(qa,qb,(qa-4)/3,F(\".41\"),0,F(\".125\")),\n          (qa,qb,F(\".41\"),qb-4,0,F(\".24\"))]\n    l0,r0=l,r\n    n=dep=0;mn=F(1); near=None\n    while jobs:\n        a,b,l,h,k,cen=jobs.pop()\n        n+=1;dep=max(dep,k)\n        g=weighted(a,b,l,h,cen,absolute,False,l0,r0,use_joint)\n        if g is not None and g<=F(\".00002\") and cen==F(\".125\"):\n            for c in (F(\".15\"),F(\".10\"),F(\".175\"),F(\".135\"),F(\".20\")):\n                g=max(g,weighted(a,b,l,h,c,absolute,False,l0,r0,use_joint))\n                if g>F(\".00002\"):break\n\n        if g is None:continue\n        if g>F(\".00002\"):\n            if g<mn:mn=g;near=(a,b,l,h)\n            continue\n        if k>=30:raise ValueError('unresolved',list(map(float,(a,b,l,h,g))))\n        if 2*(b-a)>=h-l:\n            mid=(a+b)/2;jobs.extend([(a,mid,l,h,k+1,cen),(mid,b,l,h,k+1,cen)])\n        else:\n            mid=(l+h)/2;jobs.extend([(a,b,l,mid,k+1,cen),(a,b,mid,h,k+1,cen)])\n    print('weighted parent-sharing',absolute,l0,r0,n,dep,'min gap',float(mn), 'chart',list(map(float,near)),flush=True)\n\n\n\n# Real criterion used separately for an actual even modulus <=.577 and\n# the three complementary actual charge/short cases. It is restricted to\n# the EXACT scope of the proved global physical-direction prerequisites.\ndef verify_core(mode,rlo,rhi):\n    tasks=[(Q0,Q,F(\".329\"),F(\".36\"),0)]\n    done=depth=0;mn=F(1)\n    while tasks:\n      a,b,l,h,k=tasks.pop()\n      done+=1;depth=max(depth,k)\n      c0=F(\".134\") if mode==\"cap-window\" else F(\".125\")\n      g=weighted(a,b,l,h,c0,False,False,rlo,rhi,True,mode)\n      if g is None:continue\n      if g<=F(\".000001\"):\n        for c in map(F,[\".132\",\".134\",\".128\",\".14\",\".115\"]):\n          g=max(g,weighted(a,b,l,h,c,False,False,rlo,rhi,True,mode))\n          if g>F(\".000001\"):break\n      if g>F(\".000001\"):mn=min(mn,g);continue\n      if k>=34:raise ValueError(('core residual',mode,rlo,rhi,[float(x) for x in (a,b,l,h,g)]))\n      if 2*(b-a)>=h-l:\n        m=(a+b)/2;tasks.extend([(a,m,l,h,k+1),(m,b,l,h,k+1)])\n      else:\n        m=(l+h)/2;tasks.extend([(a,b,l,m,k+1),(a,b,m,h,k+1)])\n    print('true following core',mode,rlo,rhi,done,depth,float(mn),flush=True)\n"

from fractions import Fraction as F
from functools import lru_cache
E=5*10**7; Q=F("4.69"); G=F(251,250)
B=F(".011892072"); C=F(".002714418"); J=F(".109050774"); eta=F(".001517")
m0=F(E**3,15); m4=F(E**4,100); Pi=F(355,113); Pl=F(333,106)
assert E*B**4>=1 and E*C**3>1 and E*J**8>=1
other=6*Q/E+B*B
assert 5*(1-other)>Q and (Q/5)**5*120<4**4
p=F(".43635"); assert other+4*J<p
def a5(p):return ((Q-4*(1-p))/5)**5*120/(24*(1-p))
for v,p1 in [(".70225",".0084932"),(".13385",".0017338"),(".12742",".0016573")]:
    k=F(v); p1=F(p1)
    assert a5(p)<k**4 and other+k*B<p1
    p=p1
assert ((4*(1-p)/Q)*(1-F(1,E)))**4/24>F(".01")
assert a5(p)<F(".12734")**4
alpha=(6*Q+100)/E
assert alpha+F(".12734")*B<eta

rem=eta/(1-eta); mesh=4*Pi/m4/(1-eta)
rel=F(".001843"); rel2=rem+mesh
assert (rel-mesh)**2>rem**2*(1+(2/Pl)**2)
assert rel>rem*(1+2/(3*Pl))+mesh
assert F(".875")*rel<F(".001613") and F(".875")*rel2<F(".001330")
r=F(".95")
assert F(".478")**4>1-r+rel
assert r*F(7,11)-(1-r+rel)>((1+F(".478"))/2)**2
assert (4*G*(1-eta))**4>r*F("4.06")**4

lam=F(".69"); eSmall=F(".000032")
# m>=.01 e^4, N>=(1-eta)m, and d|\partial F|>=4N.
# Ranks at most two have cardinality <= e(e+1)/2.
assert (1+F(1,E))/2*B**3<eSmall*lam*4*(1-eta)/100
assert lam*B<F(".011")
assert Q/(1-eta)<5
T=F("1.05005")
assert (G/T)**4>F(".835")

@lru_cache(None)
def cbrt(x,G=10**9):
    assert x>0
    A=x.numerator*G**3
    threshold=(A+x.denominator-1)//x.denominator
    lo,hi=0,128*G
    while hi**3<threshold:hi*=2
    while hi-lo>1:
        y=(lo+hi)//2
        if y**3>=threshold:hi=y
        else:lo=y
    assert (hi-1)**3<threshold<=hi**3
    return F(hi,G)

# The entire lower interval is the already verified all-rank strip at this E.
from functools import lru_cache
Q0=F("4.685"); Split=Q0
Tw=F("1.07905"); R=F(".749"); NU=F("4.48")
assert (G/Tw)**4>R
qmesh=F(2,m4); amesh=F(10,m4)
def shelf0(d):
    return 5*d-min(d,F(1,3))+4*alpha+eta+amesh
def chi0(q,S,nu):
    return min(q*B/lam**3,S**4*B/(lam*(1-eSmall)*nu)**3)
def deep0(z,g,S):
    h=z-eta-g-qmesh
    return g if h<=0 else min(g,C*cbrt(S**4/h))
weak=[]
for i in range(4685,4690):
    q,qh=F(i,1000),F(i+1,1000)
    D=qh-4;b=(q-4)/3;gam=lam*qh*B
    S=shelf0(D)
    Br=5-qh+b;Lr=F(16,3)-qh+4*b/3
    assert Br<Lr<=1
    sub=min(S,qh-3*Br-Lr+4*eta+amesh)
    mixed=S**2*sub**2*B/(lam*(1-eSmall)*F("4.06"))**3
    loss=min(chi0(qh,S,F("4.06")),mixed)+gam+deep0(b,gam,S)+3*alpha+eta+amesh
    t=((qh+8)/3+loss)/(4*(1-alpha))
    assert t<Tw
    weak.append((loss,t,q,qh,F(2)*(q-4)/3-loss))
rw=F(".9697")
RH=F(".884")
assert rw**4>RH
assert 4*G*(1-alpha)/rw+min(q[4] for q in weak if q[2]>=Split)>NU
print('true weak scalar loss, t, q interval',list(map(float,max(weak))),flush=True)

# Actual y/Y interval quotas. For k=4 a cap on the width is independent
# of where the true y interval starts; for k<4 use only the true lower bound.
def bm(p,k):
    if k==4:return p**4
    if k==3:return p**3*(4-3*p)
    if k==2:return p*p*(6-8*p+3*p*p)
    return 1-(1-p)**4
@lru_cache(None)
def pcap(d,a,w=None,rr=R):
    # Same four outward genuine binomial caps, on one common integer mesh.
    # Avoid repeated Fraction exponentiation during the monotone search.
    N=2**22
    N2,N4=N*N,N**4
    top=N
    def numerator(m,k):
        if k==4:return m**4
        if k==3:return m**3*(4*N-3*m)
        if k==2:return m*m*(6*N2-8*N*m+3*m*m)
        return N4-(N-m)**4
    for k in (4,3,2,1):
        off=max(F(0),1-max(F(0),k*a-d))
        if k==4 and w is not None:off=min(off,4*w)
        cap=1-rr+rr*min(F(1),(off+qmesh)/(1-eta))
        target=cap.numerator*N4//cap.denominator
        if numerator(top,k)<=target:continue
        bot=0
        while top-bot>1:
           mid=(bot+top)//2
           if numerator(mid,k)>target:top=mid
           else:bot=mid
    return F(top,N)

def cut(d,z):return (max(F(0),(d-z)/3),max(F(0),(d-2*z)/3))
from math import factorial
pi=F(3141592653589793238,10**18)
def arct(a):
    return sum((-1)**k*F(1,a**(2*k+1)*(2*k+1)) for k in range(28))
assert abs(pi-16*arct(5)+4*arct(239))+F(16,5**57*57)+F(4,239**57*57)<F(1,10**18)
eT=F(1,10**9)
@lru_cache(None)
def trig(cen,u):
    x=pi*((2*(u-cen)+1)%2-1)
    assert abs(x)<4
    D=10**14; W=10**16
    xq=round(D*x);m=xq*xq
    assert abs(xq)<=4*D
    # Integer fixed-point alternating Taylor recursion. The first rounding
    # costs <1/W. For cos the second factor is <=4/3 and all later <=8/15;
    # for sin the second is <=4/5 and all later <=8/21.
    # Every term error is <=3/W, and |x-xq/D|<=1/(2D).
    # Including 22 terms and the alternating remainder costs <1e-12.
    sc=cc=W
    ss=st=xq*(W//D)
    for k in range(1,22):
        cc=-(cc*m)//(D*D*(2*k-1)*(2*k))
        st=-(st*m)//(D*D*(2*k)*(2*k+1))
        sc+=cc;ss+=st
    assert F(4)**44/factorial(44)<F(1,10**20)
    assert F(66,W)+F(1,2*D)+F(1,10**20)<F(1,10**12)
    return F(ss,W),F(sc,W)
@lru_cache(None)
def integral(cen,l):
    assert 0<=l<=Q-4
    return l+(trig(cen,l)[0]-trig(cen,F(0))[0])/(2*pi)-eT
@lru_cache(None)
def top(cen,l,h):
    assert l<=h and 0<=l<=h<=Q-4 and max(abs(l-cen),abs(h-cen))<F(1,2)
    if l<=cen<=h:return F(2)
    return min(F(2),1+max(trig(cen,l)[1],trig(cen,h)[1])+eT)
@lru_cache(None)
def bottom(cen,v):
    if v+cen>=F(1,2):return F(0)
    return max(F(0),1+trig(cen,-v)[1]-eT)

# Coupled same-density even root. The lower t for a given live rho is
# max(T,G*rho^(-1/4)), before the comparison optimizes over rho.
rs=(G/T)**4; Tg=F("1.081")
def rz(r,t,x):
    return x**4-r*(t-1)-(1-r*t)*x-r*rel2
D2=F(".583")
assert R<rs<RH and R*Tg**4>G**4 and Tw<Tg
assert rz(rs,T,D2)>0 and rz(RH,T,F(1,2))<0
assert R>rel and Tg-1-Tg/2+rel2<0
q0=4*F(1,2)**3-1+R*T
assert q0>0
der=RH*F(1,2)/q0
budget=Q-4*(1-alpha)*T
assert budget*der<4*(1-alpha)
# On the shadow-saturated branch t=G*rho^(-1/4), x' is negative,
# and |x'|<=1/q0. The entire height product instead increases to rs.
assert F(3,4)*Tg/2+rel2<1 and budget/q0<(1-alpha)*T/rs*(F(3,2)-F(".05"))
# Minimize the analogous lower absolute budget on the same shadow-saturated
# curve. This derivative uses a capped valid H lower, never its unproved upper.
HCAP=F(".77")
assert 4*(1-alpha)>HCAP*der/F(9,4)
assert (1-alpha)*T/rs>HCAP/(q0*F(9,4))
NU2=F("4.680")
assert NU<NU2 and HCAP>(NU2-4*(1-alpha)*T)*(1+D2)
@lru_cache(None)
def powerceil(x,k,n=26):
    assert 0<=x<=2**k and n>=1
    S=2**(n-1)
    A=x.numerator*S**k
    threshold=(A+x.denominator-1)//x.denominator
    lo,hi=0,2*S
    while hi-lo>1:
        y=(lo+hi)//2
        if y**k>=threshold:hi=y
        else:lo=y
    return F(hi,S)

@lru_cache(None)
def band_control(l,h):
    r=max(l,min(h,rs))
    low=max(T,powerceil(G**4/r,4)-F(2,2**26))
    a,b=F(0),F(1)
    for _ in range(26):
        q=(a+b)/2
        if rz(r,low,q)>0:b=q
        else:a=q
    return low,b

@lru_cache(None)
def union_mass(dl,dh,vl,vh,zl,rr):
    # If all four labels lie in one prefix's two distinct charge windows,
    # the accepted offset lies in one of five real slabs. No independent slots.
    pieces=[]
    for j in range(5):
        lo=min((d+8*vl)/3+j*(1-d) for d in (dl,dh))
        hi=max((d+12*vh-4*zl)/3+j*(1-d) for d in (dl,dh))
        lo,hi=max(F(0),lo),min(F(1),hi)
        if lo<=hi:pieces.append((lo,hi))
    e=F(0);last=F(0)
    for lo,hi in sorted(pieces):
        if hi>=last:e+=hi-max(lo,last);last=hi
    cap=1-rr+rr*min(F(1),(e+len(pieces)*qmesh)/(1-eta))
    return min(F(1),powerceil(cap,4))

def tail_cost(rows,dl,dh,zl,zh,gamma,S,rr):
    running_max=F(0)
    total=F(0)
    for v,score in rows:
        if score>running_max:
            x=max(F(0),v-zh)
            p=pcap(dh,zl,x,rr) if zl>dh/3 else F(1)
            h=x-eta-gamma*p-qmesh
            mass=gamma if h<=0 else min(gamma,C*cbrt(S**4/h))
            total+=(score-running_max)*mass
            running_max=score
    return total

@lru_cache(None)
def collision_cost(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,S,firstmax):
    # One shared count ledger for the two physically translated windows.
    dl,dh=ql-4,qh-4
    assert sh<1-dh
    S0=shelf0(dh)
    Sb=S0-max(F(0),sl-eta-amesh)
    coeff=B/(lam*(1-eSmall)*nu)**3
    K=firstmax*4*coeff*S0**3
    f2=top(cen,F(0),sh)
    rows=[]
    for j in range(48):
        vl=zl+(dh-zl)*j/48; vh=zl+(dh-zl)*(j+1)/48
        a=(dl+2*vl)/3;w=max(F(0),(vh-zl)/3)
        pp=pcap(dh,a,w,rr)
        # Direct minimum for y in the shelf-shifted interval.
        bb=min((d+2*vl)/3+1-d for d in (dl,dh))
        qq=pcap(dh,bb,w,rr)
        total=union_mass(dl,dh,vl,vh,zl,rr)
        if K<=f2:
            p=min(pp,total);q=min(qq,total-p)
        else:
            q=min(qq,total);p=min(pp,total-q)
        credit=bottom(cen,vh)*(1-pcap(dh,vl,None,rr))
        rows.append((vl,f2*p+K*q-credit))
    return firstmax*coeff*Sb**4+tail_cost(rows,dl,dh,zl,zh,gamma,S,rr)


def union_outer(boxes,dl,dh,rr):
    # Every unordered pattern of four memberships in the enclosing windows.
    if not boxes:return F(0)
    def patterns(n,j=0,a=F(0),b=F(0)):
        if j==len(boxes)-1:
            ll,hh=boxes[j]
            yield (max(F(0),a+n*ll-dh),min(F(1),b+n*hh-dl))
        else:
            ll,hh=boxes[j]
            for i in range(n+1):yield from patterns(n-i,j+1,a+i*ll,b+i*hh)
    spans=sorted({(l,h) for l,h in patterns(4) if l<=h})
    e=end=F(0);k=0
    for l,h in spans:
        if h>=end:
            e+=h-max(l,end);end=h;k+=1
    f=1-rr+rr*min(F(1),(e+k*qmesh)/(1-eta))
    return min(F(1),powerceil(f,4))

@lru_cache(None)
def linked_three(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,th,S,firstmax):
    assert th>0
    dl,dh=ql-4,qh-4
    assert sh<1-dh
    S0=shelf0(dh); Sb=S0-max(F(0),sl-eta-amesh)
    coeff=B/(lam*(1-eSmall)*nu)**3
    K=firstmax*4*coeff*S0**3
    F2=top(cen,F(0),sh);F3=top(cen,F(0),th)
    dd=deep0(zl,gamma,S)
    rows=[]
    for i in range(48):
        v0=zl+(dh-zl)*i/48; v1=zl+(dh-zl)*(i+1)/48
        credit=bottom(cen,v1)*(1-pcap(dh,v0,None,rr))
        # The large-parent class cannot be a type-2 OR shifted-shelf failure.
        a3=max(v0,(dl+v0)/3,dl/3+zl/3);c3=v1+th
        if a3<=c3:
            large=F3*pcap(dh,a3,c3-a3,rr)-credit
        else:large=F(0)
        # Small class. The retained high (when present) is <=s2,max,
        # both retained short costs <=u. This forces a separate higher onset.
        a2=(dl+2*v0)/3;c2=v1+sh
        a3=max(v0,(dl+v0)/3,dl-sh-th);c3=v1+th
        a4=min((D+2*v0)/3+1-D for D in (dl,dh));c4=v1+sh+1-dl
        first=[(a,b) for a,b in ((a2,c2),(a3,c3)) if a<=b]
        last=[(a4,c4)] if a4<=c4 else []
        pq=union_outer(first+last,dl,dh,rr)
        a=sum(pcap(dh,u,v-u,rr) for u,v in first)
        b=pcap(dh,a4,c4-a4,rr) if last else F(0)
        fp=max(F2,F3) if len(first)==2 else (F2 if a2<=c2 else (F3 if a3<=c3 else F(0)))
        if fp>=K:p=min(a,pq);q=min(b,pq-p)
        else:q=min(b,pq);p=min(a,pq-q)
        q0=fp*p+K*q-credit
        if v1>2*zl:
            extra=min(F2,F3)*pcap(dh,a3,c3-a3,rr) if a3<=c3 and a2<=c2 else F(0)
            q0+=extra
        rows.append((v0,max(large,q0)))
    return firstmax*coeff*Sb**4+tail_cost(rows,dl,dh,zl,zh,gamma,S,rr)



def true_shifted_shell_cap(ql,qh,zl,zh,a,rr):
    dl,dh=ql-4,qh-4
    lo=5-qh+a+(dl+2*zl)/3
    U=min(F(1),pcap(dh,lo,None,rr))
    if rr<F(".829"):return U
    hi=1+a+max(F(0),(dh-zl)/3)
    lo-= (dh+F(1,2))/4
    hi-= (dl+F(1,2))/4
    assert 0<lo<=hi<F(2)
    c=min(F(1),max(trig(F(0),lo/2)[1],trig(F(0),hi/2)[1])+eT)
    L=F(".785") if rr>=F(".835") else F(".780")
    if c<1:U=min(U,(1-L)/(1-c))
    return U

@lru_cache(None)
def forward_weight(ql,qh,b,zl,zh,cen,S,nu,firstmax,rr,gamma):
    def shifted(a):
        if a<=0:return S
        b4=5-qh+a
        l0=F(16,3)-qh+4*a/3
        l2=max(F(0),(ql-4-zh)/3)
        assert b4+l2<=l0<=1
        tail=true_shifted_shell_cap(ql,qh,zl,zh,a,rr)
        lo=3*b4+l0-4*eta-amesh+max(F(0),l2-eta-amesh-gamma*tail)
        return min(S,qh-lo)
    def product(u):
        d=ql-4
        return shifted(max(F(0),d-2*u))*shifted(max(F(0),(d-u)/2))*shifted(d/3)**2
    # The no-tall failures are contained in the sum of four different nested
    # cheap sets. Apply the exact heterogeneous Plunnecke theorem to the same
    # seed and separately to the same early-anchor parent set.
    full=chi0(qh,S,nu)
    coeff=B/(lam*(1-eSmall)*nu)**3
    total=min(full,coeff*product(zh),max(F(0),zh-b)+qmesh)
    crude=firstmax*total
    if zl<=b or b<cen:return crude
    def fl(u):return 1+trig(cen,u)[1]-eT
    def fu(u):return min(F(2),1+trig(cen,u)[1]+eT)
    comp=fu(zl)*total
    last=b
    prev=qmesh
    steps=32 if zh<=F('.325') else 16
    for i in range(1,steps+1):
        u=b+(zl-b)*i/steps
        x=zl-u
        H=x-(alpha if x<=5-qh else eta)-full-qmesh
        Ns=product(u)
        early=min(total,max(F(0),u-b)+qmesh,coeff*Ns)
        if H>0:
            early=min(early,Ns/(E*H**3))
            # Disjoint actual strict seed plus the later parents both live
            # in the allowed anchor. The true e^{-1/4} is monotone after
            # scaling, so the full ratio is maximized at B.
            miss=pcap(qh-4,zl,x,rr)
            eta_seed=eSmall+F(1,10**10)
            assert F(4,100)*lam*(1-eta)*E**2>10**10
            Delta=lam*((1-eta_seed)*(1-F(1,E))*nu-qh*miss)
            join=H+Delta*B
            if join>0:early=min(early,Ns*B**4/join**3)

        # Actual first-failure top offsets are a submeasure of the grid.
        # Between two cumulative caps, a shorter interval can add only its
        # normalized actual grid length. This is an independent score credit.
        diff=max(F(0),early-prev-qmesh)
        w=min(u-last,diff)
        sine=max(F(0),min(trig(cen,last)[0],trig(cen,u)[0])-eT)
        credit=2*Pl*sine*(diff*w-w*w/2)
        comp+=max(F(0),fu(last)-fl(u))*early-credit
        last=u
        prev=early
    return min(crude,comp)

def weighted(ql,qh,zl,zh,cen,absolute,small,rr=R,rhi=RH,use_joint=True,mode="normal",Pmax=F(1),Pmin=F(0),Smax=F(1),Smin=F(0),depth_mode="plain"):
    dl,dh=ql-4,qh-4
    zl=max(zl,dl/3);zh=min(zh,dh)
    if zl>zh:return None
    b=dl/3
    sl,tl=cut(dl,zh);sh,th=cut(dh,zl)
    def cap(d,a,w=None):return pcap(d,a,w,rr)
    mandatory=integral(cen,zl)+integral(cen,sl)+integral(cen,tl)
    gamma=lam*qh*B
    shellgamma=min(gamma,4*Smax**3/rr)
    S=shelf0(dh)
    if sl>0:
        ph=true_shifted_shell_cap(ql,qh,zl,zh,F(0),rr)
        S-=max(F(0),sl-shellgamma*ph-eta-amesh)
    nu=NU if absolute else NU2
    firstmax=top(cen,b,zh)
    chi=forward_weight(ql,qh,b,zl,zh,cen,S,nu,firstmax,rr,shellgamma)
    H=mandatory-chi-6*alpha-amesh
    if zh>5-qh:H-=2*eta
    if absolute:
        target=(NU2-4*(1-alpha)*T)*(1+D2)
    elif mode=="even-577":
        t0,x=band_control(rr,rhi)
        lo=max(T,powerceil(G**4/rhi,4)-F(2,2**26))
        target=min((qh-4*(1-alpha)*t0)*(1+x),(qh-4*(1-alpha)*lo)*F("1.562"))
    else:
        t0,x=band_control(rr,rhi)
        active=(mode=="linked-window" and F(".110")<=cen<=F(".150") and Pmin>=F(".30") and Smin>=F(".16"))
        base=(F(".0147") if rr>=F(".837") else F(".0142") if rr>=F(".835") else F(".0140") if rr>=F(".834") else F(".0123"))
        basem=(F(".0140") if rr>=F(".837") else F(".0135") if rr>=F(".835") else F(".0134") if rr>=F(".834") else F(".0117"))
        delta=(base if Smin>=F(".17") else basem) if active else F(0)
        sg=qh-4*(1-alpha)*t0
        target=sg*(1+x-delta)+delta*gamma
        if active and rr>=F(".835") and Smin>=F(".17") and Pmin>=F(".53"):
            # Independent first-physical-mode arc cap forces the same high H
            # to genuine width <=.04. The positive short kernel charges .005671.
            target=min(target,sg*(1+x-F(".030"))+F(".030")*gamma+F(".005671"))
        if active and Pmin>=F(".53"):
            assert sh<=F(".125") and 2*sh+cen<F(1,2)
            deltae=min(F(".05"),Smin*bottom(cen,2*sh))
            assert deltae>delta
            later=4*((1-Pmin)**3-Smin**3)/rr
            target=min(target,sg*(1+x-deltae)+deltae*gamma+(deltae-delta)*later)
    if sh>0:
        pa=cap(dh,max(zl,min(b+2*zl/3,dl-sh-th)),sh)
        pb=cap(dh,max(zl,b+zl/3),th) if th>0 else F(0)
        p1=max(pa,pb)
        f1=top(cen,F(0),sh);f2=top(cen,F(0),th)
        early=max(F(0),f1*p1-bottom(cen,min(dh,2*zh))*(1-cap(dh,zl)))
        pay=gamma*early
        if th>0:
            dd=deep0(zl,gamma,S)
            p2=cap(dh,max(2*zl,b+4*zl/3),th)
            d1=min(p1,cap(dh,2*zl,sh))
            late=max(F(0),f1*d1+f2*p2-bottom(cen,dh)*(1-cap(dh,2*zl)))
            dp=max(F(0),f1*d1-bottom(cen,dh)*(1-cap(dh,2*zl)))
            separate=dd*max(F(0),dp-early)+min(dd*f2*p2,integral(cen,th)+2*eT+2*qmesh)
            pay+=min(separate,dd*max(F(0),late-early))
        if mode=="linked-window" and (Pmax<1 or Smax<1):
            g1=min(gamma,4*Smax**3/rr)
            gcap=min(Pmax,pcap(dh,zl,sh,rr))
            pay=min(pay,integral(cen,tl)+g1*f1*gcap)
        if mode=="small-short":
            g0=min(gamma,4*F(".17")**3/rr)
            m0=pcap(dh,zl,sh,rr)
            pay=min(pay,integral(cen,tl)+g0*f1*m0)
        if mode=="linked-window" and (Pmax<1 or Smax<1) and H-pay<=target+F(".000001"):
            gamma_small=min(gamma,4*Smax**3/rr)
            per=cost=F(0)
            assert zl>sh
            for i in range(48):
                v0=zl+(dh-zl)*i/48;v1=zl+(dh-zl)*(i+1)/48
                m=(dl+2*v0)/3;n=v1+sh
                if m>n:continue
                p=pcap(dh,m,n-m,rr)
                cap0=Pmax if mode=="linked-window" else F(1)
                if rr>=F(".835") and v0>=F(".435"):
                    cap0=min(cap0,F(".53"))
                s0=Smin
                f=f1*min(p,cap0)-bottom(cen,v1)*max(s0,1-pcap(dh,v0,None,rr))
                if f>per:
                    x=max(F(0),v0-zh)
                    ep=pcap(dh,zl,x,rr) if zl>dh/3 else F(1)
                    den=x-eta-gamma*ep-qmesh
                    mass=gamma_small if den<=0 else min(gamma_small,C*cbrt(S**4/den))
                    cost+=(f-per)*mass
                    per=f
            pay=min(pay,integral(cen,tl)+cost)
        if H-pay<=target+F(".000001"):
            exc=[]
            for j in range(48):
                vl=zl+(dh-zl)*j/48;vh=zl+(dh-zl)*(j+1)/48
                w=max(F(0),(vh-zl)/3)
                p=cap(dh,(dl+2*vl)/3,w)
                ee=f1*p-bottom(cen,vh)*(1-cap(dh,vl))
                exc.append((vl,ee))
            pay=min(pay,integral(cen,tl)+tail_cost(exc,dl,dh,zl,zh,gamma,S,rr))
            if use_joint:
                linked=collision_cost(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,S,firstmax)
                pay=min(pay,integral(cen,tl)+linked-chi)
                if th>0:
                    linked=linked_three(ql,qh,zl,zh,cen,nu,rr,gamma,sl,sh,th,S,firstmax)
                    pay=min(pay,linked-chi)
        H-=pay
    if absolute:H=min(H,HCAP)
    return H-target

def verify(absolute,l,r,qa=Q0,qb=Q,use_joint=True):
    jobs=[(qa,qb,(qa-4)/3,F(".41"),0,F(".125")),
          (qa,qb,F(".41"),qb-4,0,F(".24"))]
    l0,r0=l,r
    n=dep=0;mn=F(1); near=None
    while jobs:
        a,b,l,h,k,cen=jobs.pop()
        n+=1;dep=max(dep,k)
        g=weighted(a,b,l,h,cen,absolute,False,l0,r0,use_joint)
        if g is not None and g<=F(".00002") and cen==F(".125"):
            for c in (F(".15"),F(".10"),F(".175"),F(".135"),F(".20")):
                g=max(g,weighted(a,b,l,h,c,absolute,False,l0,r0,use_joint))
                if g>F(".00002"):break

        if g is None:continue
        if g>F(".00002"):
            if g<mn:mn=g;near=(a,b,l,h)
            continue
        if k>=30:raise ValueError('unresolved',list(map(float,(a,b,l,h,g))))
        if 2*(b-a)>=h-l:
            mid=(a+b)/2;jobs.extend([(a,mid,l,h,k+1,cen),(mid,b,l,h,k+1,cen)])
        else:
            mid=(l+h)/2;jobs.extend([(a,b,l,mid,k+1,cen),(a,b,mid,h,k+1,cen)])
    print('weighted parent-sharing',absolute,l0,r0,n,dep,'min gap',float(mn), 'chart',list(map(float,near)),flush=True)



# Real criterion used separately for an actual even modulus <=.577 and
# the three complementary actual charge/short cases. It is restricted to
# the EXACT scope of the proved global physical-direction prerequisites.
def verify_core(mode,rlo,rhi):
    tasks=[(Q0,Q,F(".329"),F(".36"),0)]
    done=depth=0;mn=F(1)
    while tasks:
      a,b,l,h,k=tasks.pop()
      done+=1;depth=max(depth,k)
      c0=F(".134") if mode=="cap-window" else F(".125")
      g=weighted(a,b,l,h,c0,False,False,rlo,rhi,True,mode)
      if g is None:continue
      if g<=F(".000001"):
        for c in map(F,[".132",".134",".128",".14",".115"]):
          g=max(g,weighted(a,b,l,h,c,False,False,rlo,rhi,True,mode))
          if g>F(".000001"):break
      if g>F(".000001"):mn=min(mn,g);continue
      if k>=34:raise ValueError(('core residual',mode,rlo,rhi,[float(x) for x in (a,b,l,h,g)]))
      if 2*(b-a)>=h-l:
        m=(a+b)/2;tasks.extend([(a,m,l,h,k+1),(m,b,l,h,k+1)])
      else:
        m=(l+h)/2;tasks.extend([(a,b,l,m,k+1),(a,b,m,h,k+1)])
    print('true following core',mode,rlo,rhi,done,depth,float(mn),flush=True)
DENS=list(map(F,[".834",".835",".8355",".8358",".8361",".837",".839",".84"]))

DENS=list(map(F,[".834",".835",".8355",".8358",".8361",".837",".839",".84"]))

DENS=list(map(F,[".829",".831",".833",".834",".835",".8355",".8358",".8361",".837",".839",".841",".844",".847",".850",".852"]))
CUTZ=list(map(F,[".315",".320",".327",".333",".338",".343",".350",".360",".375"]))
P=list(map(F,["0",".30",".48",".53",".538",".546",".558",".58",".64",".66"]))
Z0,Z1=F(0),F(1)
args0=[("even-577",Z1,Z0,Z1,Z0)]
args0.append(("linked-window",Z1,Z0,F(".16"),Z0))
P2=list(map(F,["0",".30",".48",".54",".60",".66"]))
for i,j in zip(P2,P2[1:]):args0.append(("linked-window",j,i,F(".17"),F(".16")))
for i,j in zip(P,P[1:]):args0.append(("linked-window",j,i,Z1,F(".17")))
ARGS=tuple(args0)
TOL=F(1,100000000)
CENTERS=list(map(F,[".124",".128",".134",".136",".142",".116",".150",".108",".16"]))

import ast,math
class ApproximateProposer(ast.NodeTransformer):
    def visit_ImportFrom(self,node):
        if node.module=="fractions" and any(v.name=="Fraction" for v in node.names):return None
        return node
    def visit_FunctionDef(self,node):
        if node.name in {'cbrt','powerceil','pcap','trig'}:return None
        return self.generic_visit(node)
    def visit_Assert(self,node):
        return ast.Pass()
def Fl(a,b=None):
    return float(a) if b is None else float(a)/float(b)
num={"F":Fl}
from functools import lru_cache
@lru_cache(None)
def acbrt(x,G=10**9):return math.ceil(x**(1/3)*G)/G
@lru_cache(None)
def apower(x,k,n=26):
    N=2**(n-1)
    return math.ceil(x**(1/k)*N)/N
@lru_cache(None)
def apcap(d,a,w=None,rr=.749):
    upper=1.
    N=2**22
    for k in (4,3,2,1):
        off=max(0.,1-max(0.,k*a-d))
        if k==4 and w is not None:off=min(off,4*w)
        cap=1-rr+rr*min(1,(off+num["qmesh"])/(1-num["eta"]))
        if num["bm"](upper,k)<=cap:continue
        lower=0.
        for _ in range(22):
            q=(lower+upper)/2
            if num["bm"](q,k)>cap:upper=q
            else:lower=q
    return upper
@lru_cache(None)
def atrig(c,u):
    x=math.pi*((2*(u-c)+1)%2-1)
    return math.sin(x),math.cos(x)
num.update(cbrt=acbrt,powerceil=apower,pcap=apcap,trig=atrig)
exec(compile(ast.fix_missing_locations(ApproximateProposer().visit(ast.parse(MATHEMATICS))),"proposer","exec"),num,num)
def real_core(r,h):
    jobs=[(Q0,Q,a,b,0,ARGS) for a,b in zip(CUTZ,CUTZ[1:])]
    n=DEP=real_n=prev=0;mm=F(1);ncert=0
    nc=list(map(float,CENTERS))
    while jobs:
        a,b,u,v,d,args=jobs.pop();n+=1;DEP=max(DEP,d)
        if n%128==0:
            print("exact proof progress (proposal order only)",r,h,n,d,real_n,ncert,flush=True)
        rr=(float(r),float(h))
        abuv=tuple(map(float,(a,b,u,v)))
        def approx(c,ca):
           ca=tuple(float(x) if isinstance(x,F) else x for x in ca)
           try:
                w=num["weighted"](*abuv,c,False,False,*rr,True,*ca)
                return -1. if w is None else float(w)
           except (AssertionError,ArithmeticError,ValueError):
                return -1.
        pos=None
        # A successful ordinary proof is useful to every actual subcase.
        ranking=sorted((approx(c,()),i) for i,c in enumerate(nc))[::-1]
        for ap,i in ranking:
            if ap<=0:break
            w=weighted(a,b,u,v,CENTERS[i],False,False,r,h,True)
            real_n+=1
            if w is None or w>TOL:pos=F(1) if w is None else w;break
        if pos is not None:
            mm=min(mm,pos);ncert+=len(args);continue
        pending=[]
        for ca in args:
            ranks=sorted((approx(c,ca),i) for i,c in enumerate(nc))[::-1]
            mb=F(-1)
            for ap,i in ranks:
                if ap<=0 and d<37:break
                g=weighted(a,b,u,v,CENTERS[i],False,False,r,h,True,*ca)
                real_n+=1
                if g is None:mb=F(1);break
                mb=max(mb,g)
                if mb>TOL:break
            if mb>TOL:mm=min(mm,mb);ncert+=1
            else:pending.append((ca,mb))
        if not pending:continue
        if d>=37:
            raise ValueError(('actual real unresolved',r,h,tuple(map(float,(a,b,u,v))),[(x,float(y)) for x,y in pending]))
        todo=tuple(x for x,y in pending)
        if 2*(b-a)>=v-u:
           x=(a+b)/2;jobs.extend([(a,x,u,v,d+1,todo),(x,b,u,v,d+1,todo)])
        else:
           x=(u+v)/2;jobs.extend([(a,b,u,x,d+1,todo),(a,b,x,v,d+1,todo)])
    print('final exact cover using proposal order',r,h,n,DEP,ncert,real_n,float(mm),flush=True)


assert 4*(F(".685")+2*F(".315"))/3>F("1.69") and 1-F(".829")<F(".66")**4
for l,r in [(F(".8355"),F(".83565")),(F(".83565"),F(".83574")),(F(".83574"),F(".8358"))]:
    real_core(l,r)
assert rs<F(".8358")
real_core(F(".8358"),F(".841"))
