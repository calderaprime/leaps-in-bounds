import LeapsInBounds.Proofs.Z14129.AssemblyTables
open CC Nat List
@mf:∀(j x i:K),i≠j->tb x j=zf->tb (x+2^j) i=tb x i
 |0,x,i,h,B=>by
   .⟨k,rfl⟩:∃k,i=k+1:=⟨i-1,by og⟩;rw[zl,zl];$f2:x%2=0:=by rw[zn]at B;!at B;~
   $:(x+2^0)/2=x/2:=by !;~
   rw[this]
 |j+1,x,0,_,_=>by
   rw[zn,zn];$:(x+2^(j+1))%2=x%2:=by rw[½];~
   rw[this]
 |j+1,x,i+1,h,B=>by
   rw[zl,zl];$hdiv:(x+2^(j+1))/2=x/2+2^j:=by rw[½];~
   rw[hdiv];\mf j (x/2) i Ω (by rw[<-zl];\B)
@nz(x j:K)(B:tb x j=zf):tb (x+2^j) j=ze:=by rw[kX x (2^j),testBit_two_pow_add_eq,B];rfl
@mn{x y:K}(h:x&&&y=x):x<=y:=calc x=x&&&y:=h.symm
  _<=y:=and_le_right
@mu{x y i:K}(h:x&&&y=x) (B:tb x i=ze):tb y i=ze:=by $:=congrArg (λa=>tb a i) h;![zg,B]at this;\this
@sc:∀(t a:K),tb (a+1) t=ze->tb a t=zf->(∀j<t,tb a j=ze&tb (a+1) j=zf)&(∀i>t,tb (a+1) i=tb a i)
 |0,a,D,h0=>by
   co
   · ,j F;~
   · ,i G;.⟨k,rfl⟩:∃k,i=k+1:=⟨i-1,by og⟩;rw[zl,zl];$f2:a%2=0:=by
      rw[zn]at h0;!at h0;~
     $:(a+1)/2=a/2:=by~
     rw[this]
 |t+1,a,D,h0=>by
   rw[zl]at D h0;$hodd:a%2=1:=by
     bq h:a%2=1
     · \h
     · ef;$heq:(a+1)/2=a/2:=by~
       rw[heq,h0]at D;\bnc D
   $hdiv:(a+1)/2=a/2+1:=by~
   rw[hdiv]at D;.⟨hlow,f3⟩:=sc t (a/2) D h0;co
   · ,j F;cs j with
     |zero=>
       co
       · rw[zn];![hodd]
       · rw[zn];$:(a+1)%2=0:=by~
         ![this]
     |succ j=>
       $hj':j<t:=by~
       .⟨ha,ha1⟩:=hlow j hj';co
       · rw[zl];\ha
       · rw[zl,hdiv];\ha1
   · ,i G;.⟨k,rfl⟩:∃k,i=k+1:=⟨i-1,by og⟩;rw[zl,zl,hdiv];\f3 k Ω
@vo(b y:K)(A:tb b y=ze):b^^^(b&&&(b-1))=1<<<y\/tb (b&&&(b-1)) y=ze:=by
 bq hr:tb (b&&&(b-1)) y=ze
 · \zd hr
 · left;$hb:0<b:=by
    cs b with
    |zero=>!at A |succ b=>og
   $f:tb (b-1) y=zf:=by
    bq h:tb (b-1) y=ze
    · ef;ay hr;rw[zg,A,h];rfl
    · \(´).mpr h
   $f4:b-1+1=b:=by~
   .⟨hlow,f3⟩:=sc y (b-1) (by rw[f4];\A) f;ay (zo).mpr;,i;rw[zh,zg,shiftLeft_eq,¡,testBit_two_pow];bq G:i=y
   · sb G;![A,f]
   · $f5:(tb b i^^(tb b i&&tb (b-1) i))=zf:=by
       bq hlt:i<y
       · .⟨-,hb1⟩:=hlow i hlt;rw[f4]at hb1;![hb1]
       · $:=f3 i Ω;rw[f4]at this;![<-this]
     ![f5,show ¬y=i from λh=>G h.symm]
@qa(p:K->K × Q):∀(E b y:K),(cg p E b).2=ze->tb b y=ze->(p (1<<<y)).2=ze
 |0,b,y,l,A=>by so[cg]at l;rw[nD]at l;sb l;!at A
 |E+1,b,y,l,A=>by
   bq hb:b=0
   · sb hb;!at A
   · $b4:cg p (E+1) b=(let τ:=b&&&(b-1);let r1:=p (b^^^τ)
        be !r1.2§r1§let r2:=cg p E τ;(r1.1+r2.1,r2.2)):=by
      :cg p (E+1) b=_;rw[cg];![hb]
     rw[b4]at l;so[]at l;bq hr1:(p (b^^^(b&&&(b-1)))).2=ze
     ·
      $a7:(cg p E (b&&&(b-1))).2=ze:=by
       bq h2:(cg p E (b&&&(b-1))).2=ze
       · \h2
       · ef;$hf:(cg p E (b&&&(b-1))).2=zf:=(´).mpr h2;![hr1,hf]at l
      rc vo b y A with f5|γ
      · rw[<-f5];\hr1
      · \qa p E _ y a7 γ
     · ef;$hf:(p (b^^^(b&&&(b-1)))).2=zf:=(´).mpr hr1;![hf]at l
§mv(j q:K):K:=q|||((q&&&kk j)<<<2^j)
def nu:LN->K->K
 |[],q=>q |j::js,q=>nu js (mv j q)
@ua(q:K):cy q=nu [0,1,2,3,4,5,6,7,8,9,10,11,12,13] q:=ρ
@rg(y:K)(A:y<˚):∀(js:LN) (q:K),(∀j∈js,j<14)->(tb (nu js q) y=ze↔∃x,tb q x=ze&x&&&y=x&∀j,j∉js->tb x j=tb y j)
 |[],q,_=>by
   co
   · ,h;\⟨y,h,by ![Nat.and_self],λj _=>rfl⟩
   · uu ⟨x,B,f,a8⟩;$hxy:x=y:=by
      ay (zo).mpr;,j;\a8 j (by !)
     rwa[hxy]at B
 |j::js,q,hjs=>by
   $F:j<14:=hjs j (by !);$hjs':∀k∈js,k<14:=λk hk=>hjs k (by ![hk]);:tb (nu js (mv j q)) y=ze↔_;rw[rg y A js (mv j q) hjs'];co
   · uu ⟨x',hx',hsub',a8'⟩;$hx'lt:x'<˚:=by
      $:=mn hsub';~
     rw[mv,zi,zk]at hx';so[bot]at hx';rc hx' with C|a3
     · \⟨x',C,hsub',λk hk=>a8' k (λhkjs=>hk (by ![hkjs]))⟩
     ·
      so[µ,zp]at a3;.⟨hge,a3⟩:=a3;rw[zg]at a3;so[µ]at a3;.⟨C,v⟩:=a3;$b2:tb (x'-2^j) j=zf:=by
       $hx'j:x'-2^j<˚:=by $:=sub_le x' (2^j);~
       rw[lc j (x'-2^j) F hx'j]at v;bq hb:tb (x'-2^j) j=ze
       · ![hb]at v
       · \(´).mpr hb
      rf⟨x'-2^j,C,?_,?_⟩
      ·
       ay (zo).mpr;,i;rw[zg];bq I:tb (x'-2^j) i=ze
       · $I':tb x' i=ze:=by
           $hne:i≠j:=by ,hij;rw[hij,b2]at I;\bnc I
           $h:=mf j (x'-2^j) i hne b2;rw[show x'-2^j+2^j=x' by og]at h;rw[h];\I
         ![I,mu hsub' I']
       · ![(´).mpr I]
      · ,k hk;$hkjs:k∉js:=λh=>hk (by ![h]);$N:k≠j:=λh=>hk (by ![h]);$h:=mf j (x'-2^j) k N b2;rw[show x'-2^j+2^j=x' by og]at h;rw[<-h];\a8' k hkjs
   · uu ⟨x,B,f,a8⟩;$hxlt:x<˚:=by
      $:=mn f;~
     bq hxyj:tb x j=tb y j
     · rf⟨x,?_,f,?_⟩
       · rw[mv,zi,B];rfl
       · ,k hk;bq N:k=j
         · sb N;\hxyj
         · \a8 k (by ![N,hk])
     ·
      $hxj:tb x j=zf:=by
       bq h:tb x j=ze
       · ef;ay hxyj;rw[h,mu f h]
       · \(´).mpr h
      $hyj:tb y j=ze:=by
       bq h:tb y j=ze
       · \h
       · ef;ay hxyj;rw[hxj,(´).mpr h]
      rf⟨x+2^j,?_,?_,?_⟩
      · rw[mv,zi,zk];$hge:2^j<=x+2^j:=by~
        so[hge,↓reduceIte,bot];right;rw[show x+2^j-2^j=x by og,zg,B,lc j x F hxlt,hxj];rfl
      · ay (zo).mpr;,i;rw[zg];bq G:i=j
        · rw[G,nz x j hxj,hyj];rfl
        · rw[mf j x i G hxj];bq I:tb x i=ze
          · ![I,mu f I]
          · ![(´).mpr I]
      · ,k hk;bq N:k=j
        · rw[N,nz x j hxj,hyj]
        · rw[mf j x k N hxj];\a8 k (by ![N,hk])
@va(q y:K)(A:y<˚):tb (cy q) y=ze↔∃x,tb q x=ze&x&&&y=x:=by
 rw[ua,rg y A _ q (by ,j F;!at F;og)];co
 · uu ⟨x,B,f,-⟩;\⟨x,B,f⟩
 · uu ⟨x,B,f⟩;rf⟨x,B,f,?_⟩;,j F;so[zs,mem_singleton,_root_.not_or]at F;$hj14:14<=j:=by~
   $hxf:tb x j=zf:=zj (by
      $hxlt:x<˚:=by $:=mn f;~
      calc x<˚:=hxlt
      _=2^14:=ρ
      _<=2^j:=¹ Δ hj14)
   $hyf:tb y j=zf:=zj (by calc y<˚:=A
      _=2^14:=ρ
      _<=2^j:=¹ Δ hj14)
   rw[hxf,hyf]
def ng(g u:K):K->K->LN->Prop
 |_,_,[]=>True
 |au,p,y::d=>
   y<˚&tb u y=ze&g<=jw y&jw y<=au&(jw y=au->p<=y)&ng g u (jw y) y d
def lx:LN->K
 |[]=>0 |y::d=>jw y+lx d
def lu(x:K):LN->K
 |[]=>0 |y::d=>(if x&&&y=x then 1 else 0)+lu x d
@sm(g u au p:K):∀d:LN,ng g u au p d->∀z∈d,jw z<=au
 |[],_,z,v=>by !at v
 |y::d,h,z,v=>by
   .⟨-,-,-,A,-,a1⟩:=h;so[zs]at v;rc v with rfl|v
   · \A
   · $:=sm g u (jw y) y d a1 z v;~
@qf(g u au p:K):∀d:LN,ng g u au p d->∀z∈d,g<=jw z
 |[],_,z,v=>by !at v
 |y::d,h,z,v=>by
   .⟨-,-,A,-,-,a1⟩:=h;so[zs]at v;rc v with rfl|v
   · \A
   · \qf g u (jw y) y d a1 z v
@rp(c:K):∀d:LN,(∀z∈d,jw z<=c)->lx d<=ln d*c
 |[],_=>by ![lx]
 |y::d,h=>by $ih:=rp c d (λz v=>h z (by ![v]));$A:jw y<=c:=h y (by !);:jw y+lx d<=(ln d+1)*c;rw[»,¡];~
@p9(c:K):∀d:LN,(∀z∈d,c<=jw z)->ln d*c<=lx d
 |[],_=>by ![lx]
 |y::d,h=>by $ih:=p9 c d (λz v=>h z (by ![v]));$A:c<=jw y:=h y (by !);:(ln d+1)*c<=jw y+lx d;rw[»,¡];~
§m3(s1 s2 o:K)(s:K->K):Prop:=∀x,tb s1 x=zw (x<˚&jw x=4&1<=s x)&tb s2 x=zw (x<˚&jw x=4&2<=s x)&tb o x=zw (x<˚&jw x=4&3<=s x)
@ql(b x:K):∀(js:LN) (q:K),tb (my b js q) x=ze->tb q x=ze
 |[],q,h=>h
 |j::js,q,h=>by
   $ih:=ql b x js (cond (eq (b&&&kk j) 0) q (q&&&kk j)) h;bq hc:eq (b&&&kk j) 0=ze
   · ![hc]at ih;\ih
   · $hf:eq (b&&&kk j) 0=zf:=(´).mpr hc;![hf,zg]at ih;\ih.1
@qm(b x:K)(B:˚<=x):tb (cf b) x=zf:=by
 $f:tb (cf b) x=ze->tb w4 x=ze:=by ,h;rw[<-qq]at h;\ql b x _ w4 h
 bq h:tb (cf b) x=ze
 · $hw:=f h;rw[v0]at hw;$:=mT 14 4 x B;rw[this]at hw;\bnc hw
 · \(´).mpr h
@qg(g u:K):∀(m ne au p s1 s2 o:K) (s:K->K),m3 s1 s2 o s->(cz g u m ne au (1<<<p) s1 s2 o).2=ze->¬∃d,ln d=m&ng g u au p d&lx d=ne&∀x,jw x=4->s x+lu x d<=3
 |0,ne,au,p,s1,s2,o,s,_,b3=>by uu ⟨d,bc,-,O,-⟩;$:d=[]:=length_eq_zero_iff˂bc;sb this;![lx]at O;![cz,O]at b3
 |n+1,ne,au,p,s1,s2,o,s,P,b3=>by
   uu ⟨d,bc,l,O,J⟩;cs d with
   |nil=>!at bc
   |cons y d=>
      .⟨M,j1,k8,j2,j3,a1⟩:=l;$hlen':ln d=n:=by so[zv]at bc;~
      $O':jw y+lx d=ne:=O;$hlo:(ne+n)/(n+1)<=jw y:=by
       $hle:lx d<=n*jw y:=by
         $h:=rp (jw y) d (λz v=>sm g u (jw y) y d a1 z v);rwa[hlen']at h
       rw[div_le_iff_le_mul_add_pred (by og:0<n+1)];$e:(n+1)*jw y=jw y+n*jw y:=by rw[»,¡];~
       og
      $hhi:jw y<=min au (ne-g*n):=by
       $hge:n*g<=lx d:=by
         $h:=p9 g d (λz v=>qf g u (jw y) y d a1 z v);rwa[hlen']at h
       $hmul:g*n=n*g:=º _ _;\Nat.le_min.mpr ⟨j2,by og⟩
      $j4:tb (ch ((ne+n)/(n+1)) (min au (ne-g*n)) au (1<<<p)) y=ze:=by
       rw[vn _ _ _ _ _ M];$hmin:jw y<=min au (ne-g*n):=hhi;so[zp];\⟨hlo,hmin,λh=>j3 Ω⟩
      $hup:tb (cy o) y=zf:=by
       bq h:tb (cy o) y=ze
       · ef;rw[va o y M]at h;.⟨x,hx3,j5⟩:=h;.⟨-,-,hs3⟩:=P x;rw[hs3]at hx3;so[zp]at hx3;.⟨-,w,k9⟩:=hx3;$g4:1<=lu x (y::d):=by
           :1<=(if x&&&y=x then 1 else 0)+lu x d;rw[mV j5];~
         $:=J x w;~
       · \(´).mpr h
      $f6:tb ((ch ((ne+n)/(n+1)) (min au (ne-g*n)) au (1<<<p)&&&u)&&&(al^^^cy o)) y=ze:=by
       ![zg,zh,j4,j1,r9 y M,hup]
      $b4:cz g u (n+1) ne au (1<<<p) s1 s2 o=
         (let pool:=ch ((ne+n)/(n+1))
            (min au (ne-g*n)) au (1<<<p)
          let opts:=pool&&&u&&&(al^^^cy o);be eq n 0§(1,eq opts 0)
          §let r:=cg (λb=>let q:=cf b
              cz g u n (ne-jz b) (jz b) b (s1|||q) (s2|||(s1&&&q)) (o|||(s2&&&q))) 6476 opts;(r.1+1,r.2)):=ρ
      rw[b4]at b3;bq hn:n=0
      · sb hn;so[show eq 0 0=ze from ρ,±]at b3;$b3':eq ((ch ((ne+0)/(0+1)) (min au (ne-g*0)) au (1<<<p)&&&u)&&&(al^^^cy o)) 0=ze:=b3
        rw[nD]at b3';rw[b3']at f6;!at f6
      · $hbeq:eq n 0=zf:=by
          cs n with
          |zero=>\ab rfl hn |succ k=>rfl
        so[hbeq,²]at b3;$b3':(cg (λb=>let q:=cf b
             cz g u n (ne-jz b) (jz b) b (s1|||q) (s2|||(s1&&&q)) (o|||(s2&&&q)))
             6476 ((ch ((ne+n)/(n+1)) (min au (ne-g*n)) au (1<<<p)&&&u)&&&(al^^^cy o))).2=ze:=b3
        $hrec:=qa _ 6476 _ y b3' f6;so[]at hrec;rw[vi y M]at hrec;$P':m3 (s1|||cf (1<<<y)) (s2|||(s1&&&cf (1<<<y))) (o|||(s2&&&cf (1<<<y))) (λx=>s x+(if x&&&y=x then 1 else 0)):=by
          ,x;.⟨hs1,hs2,hs3⟩:=P x;bq H:x<˚
          · $C:tb (cf (1<<<y)) x=zw (jw x=4&x&&&y=x):=rx x y H M;bq w:jw x=4<;>bq hind:x&&&y=x<;>bq D:1<=s x<;>bq h2:2<=s x<;>bq h3:3<=s x<;>![zi,zg,hs1,hs2,hs3,C,H,w,hind,D,h2,h3]<;>~
          · $C:tb (cf (1<<<y)) x=zf:=qm _ x Ω;![zi,zg,hs1,hs2,hs3,C,H]
        ex qg g u n (ne-jw y) (jw y) y _ _ _ _ P' hrec
         ⟨d,hlen',a1,by og,λx w=>by $h:=J x w;:s x+(if x&&&y=x then 1 else 0)+lu x d<=3;$g4:lu x (y::d)=(if x&&&y=x then 1 else 0)+lu x d:=ρ;og⟩
@tq{s1 s2 o:K}{s:K->K}{y:K} (P:m3 s1 s2 o s) (M:y<˚):m3 (s1|||cf (1<<<y)) (s2|||(s1&&&cf (1<<<y))) (o|||(s2&&&cf (1<<<y))) (λx=>s x+(if x&&&y=x then 1 else 0)):=by
 ,x;.⟨hs1,hs2,hs3⟩:=P x;bq H:x<˚
 · $C:tb (cf (1<<<y)) x=zw (jw x=4&x&&&y=x):=rx x y H M;bq w:jw x=4<;>bq hind:x&&&y=x<;>bq D:1<=s x<;>bq h2:2<=s x<;>bq h3:3<=s x<;>![zi,zg,hs1,hs2,hs3,C,H,w,hind,D,h2,h3]<;>~
 · $C:tb (cf (1<<<y)) x=zf:=qm _ x Ω;![zi,zg,hs1,hs2,hs3,C,H]
@ta(left ne bt g u:K):∀(cl:LN) (s1 s2 o:K) (s:K->K),m3 s1 s2 o s->(∀y∈cl,y<˚)->(bw left ne bt g u cl s1 s2 o).2=ze->¬∃d,ln d=left&ng g u bt 0 d&lx d=ne&∀x,jw x=4->s x+lu x cl+lu x d<=3
 |[],s1,s2,o,s,P,_,l=>by
   uu ⟨d,bc,f7,O,J⟩;\qg g u left ne bt 0 s1 s2 o s P l ⟨d,bc,f7,O,λx w=>by $h:=J x w;![lu]at h ⊢;og⟩
 |y::cl,s1,s2,o,s,P,a9,l=>by
   $M:y<˚:=a9 y (by !);uu ⟨d,bc,f7,O,J⟩;\ta left ne bt g u cl (s1|||cf (1<<<y)) (s2|||(s1&&&cf (1<<<y))) (o|||(s2&&&cf (1<<<y))) (λx=>s x+(if x&&&y=x then 1 else 0)) (tq P M) (λz v=>a9 z (by ![v])) l
    ⟨d,bc,f7,O,λx w=>by $h:=J x w;:s x+(if x&&&y=x then 1 else 0)+lu x cl+lu x d<=3;$g4:lu x (y::cl)=(if x&&&y=x then 1 else 0)+lu x cl:=ρ;og⟩
