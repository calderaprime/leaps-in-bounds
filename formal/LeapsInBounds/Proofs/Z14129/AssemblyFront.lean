import LeapsInBounds.Proofs.Z14129.AssemblySuffix
import LeapsInBounds.Proofs.Z14129.C9
import LeapsInBounds.Proofs.Z14129.C8
notation "A9"=>C9.ac notation "A8"=>C8.ac notation "S9"=>C9.St notation "S8"=>C8.St notation "B9"=>C9.aa notation "B8"=>C8.aa notation "D9"=>C9.bl notation "D8"=>C8.bl notation "E9"=>C9.ar notation "E8"=>C8.ar notation "H9"=>C9.ah notation "H8"=>C8.ah notation "O9"=>C9.ao notation "O8"=>C8.ao notation "M9"=>C9.bm notation "M8"=>C8.bm notation "Z9"=>C9.bz notation "Z8"=>C8.bz notation "J9"=>C9.bj notation "J8"=>C8.bj notation "R9"=>C9.kr notation "R8"=>C8.kr notation "G9"=>C9.bg notation "G8"=>C8.bg notation "I9"=>C9.bi notation "I8"=>C8.bi notation "N9"=>C9.cj notation "N8"=>C8.cj
open CC
namespace Front9
open Nat List
open C9 (ah bz ao bl fw co cp cq cr ct cu cv db br bk p0 p1 p2 p3 p4 p5 p6 p7 p8 r4 bo kr)
@pe:∀d,d<=9->fw d=up 9 d
 |0,_=>by zb
 |1,_=>by zb
 |2,_=>by zb
 |3,_=>by zb
 |4,_=>by zb
 |5,_=>by zb
 |6,_=>by zb
 |7,_=>by zb
 |8,_=>by zb
 |9,_=>by zb
 |_+10,h=>by~
@mo(d y:K)(hd:d<=9)(e:y<ˉ):tb (fw d) y=zw (ka 9 y=d):=by rw[pe d hd];\m0 9 d y e
def kh:K->K
 |0=>p0|1=>p1|2=>p2|3=>p3 |4=>p4|5=>p5|6=>p6|7=>p7 |_=>p8
@oi:∀j,j<9->kh j=kz 9 j
 |0,_=>by zb
 |1,_=>by zb
 |2,_=>by zb
 |3,_=>by zb
 |4,_=>by zb
 |5,_=>by zb
 |6,_=>by zb
 |7,_=>by zb
 |8,_=>by zb
 |_+9,h=>by~
@kq(j y:K)(m:j<9)(e:y<ˉ):tb (kh j) y=!tb y j:=by rw[oi j m];\nh 9 j y e m
@lv(y:K)(e:y<ˉ):tb ah y=ze:=by
 $h:ah=2^ˉ-1:=by zb
 rw[h,zm];![e]
def mx:K->K
 |0=>co|1=>cp|2=>cq |3=>cr|4=>ct|5=>cu |6=>cv|_=>db
@pn:∀(j y:K),j<8->y<ˉ->tb (mx j) y=!(tb y j&&!tb y (j+1))
 |0,y,_,e=>by:tb (ah^^^ ((ah^^^p0)&&&p1)) y=_;rw[zh,zg,zh,lv y e,show p0=kh 0 from ρ,show p1=kh 1 from ρ,kq 0 y Δ e,kq 1 y Δ e];cs tb y 0<;>cs tb y 1<;>rfl
 |1,y,_,e=>by:tb (ah^^^ ((ah^^^p1)&&&p2)) y=_;rw[zh,zg,zh,lv y e,show p1=kh 1 from ρ,show p2=kh 2 from ρ,kq 1 y Δ e,kq 2 y Δ e];cs tb y 1<;>cs tb y 2<;>rfl
 |2,y,_,e=>by:tb (ah^^^ ((ah^^^p2)&&&p3)) y=_;rw[zh,zg,zh,lv y e,show p2=kh 2 from ρ,show p3=kh 3 from ρ,kq 2 y Δ e,kq 3 y Δ e];cs tb y 2<;>cs tb y 3<;>rfl
 |3,y,_,e=>by:tb (ah^^^ ((ah^^^p3)&&&p4)) y=_;rw[zh,zg,zh,lv y e,show p3=kh 3 from ρ,show p4=kh 4 from ρ,kq 3 y Δ e,kq 4 y Δ e];cs tb y 3<;>cs tb y 4<;>rfl
 |4,y,_,e=>by:tb (ah^^^ ((ah^^^p4)&&&p5)) y=_;rw[zh,zg,zh,lv y e,show p4=kh 4 from ρ,show p5=kh 5 from ρ,kq 4 y Δ e,kq 5 y Δ e];cs tb y 4<;>cs tb y 5<;>rfl
 |5,y,_,e=>by:tb (ah^^^ ((ah^^^p5)&&&p6)) y=_;rw[zh,zg,zh,lv y e,show p5=kh 5 from ρ,show p6=kh 6 from ρ,kq 5 y Δ e,kq 6 y Δ e];cs tb y 5<;>cs tb y 6<;>rfl
 |6,y,_,e=>by:tb (ah^^^ ((ah^^^p6)&&&p7)) y=_;rw[zh,zg,zh,lv y e,show p6=kh 6 from ρ,show p7=kh 7 from ρ,kq 6 y Δ e,kq 7 y Δ e];cs tb y 6<;>cs tb y 7<;>rfl
 |7,y,_,e=>by:tb (ah^^^ ((ah^^^p7)&&&p8)) y=_;rw[zh,zg,zh,lv y e,show p7=kh 7 from ρ,show p8=kh 8 from ρ,kq 7 y Δ e,kq 8 y Δ e];cs tb y 7<;>cs tb y 8<;>rfl
 |_+8,_,h,_=>by~
§kl(b j q:K):K:=cond (tb b j) q (q&&&kh j)
@nf(b:K):bl b=kl b 8 (kl b 7 (kl b 6 (kl b 5 (kl b 4 (kl b 3 (kl b 2 (kl b 1 (kl b 0 r4)))))))):=ρ
@lg(b j q y:K)(m:j<9)(e:y<ˉ):tb (kl b j q) y=(tb q y&&(tb b j||!tb y j)):=by cs w:tb b j<;>![kl,w,zg,kq j y m e]
@ux(b y:K)(e:y<ˉ):tb (bl b) y=ze↔ka 9 y=4&∀j,j<9->tb y j=ze->tb b j=ze:=by
 rw[nf,lg b 8 _ y Δ e,lg b 7 _ y Δ e,lg b 6 _ y Δ e,lg b 5 _ y Δ e,lg b 4 _ y Δ e,lg b 3 _ y Δ e,lg b 2 _ y Δ e,lg b 1 _ y Δ e,lg b 0 _ y Δ e,show r4=fw 4 from ρ,mo 4 y Δ e];so[µ,bot,zp];co
 · uu ⟨⟨⟨⟨⟨⟨⟨⟨⟨η,h0⟩,B⟩,C⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩;rf⟨η,λj m l=>?_⟩;match j,m with
   |0,_=>\h0.resolve_right (by ![l]) |1,_=>\B.resolve_right (by ![l]) |2,_=>\C.resolve_right (by ![l]) |3,_=>\h3.resolve_right (by ![l]) |4,_=>\h4.resolve_right (by ![l]) |5,_=>\h5.resolve_right (by ![l]) |6,_=>\h6.resolve_right (by ![l]) |7,_=>\h7.resolve_right (by ![l]) |8,_=>\h8.resolve_right (by ![l]) |_+9,m=>og
 · uu ⟨η,f⟩;$g:∀j,j<9->tb b j=ze\/(!tb y j)=ze:=by
    ,j m;bq l:tb y j=ze
    · \zc (f j m l)
    · \zd (by ![(´).mpr l])
   ex⟨⟨⟨⟨⟨⟨⟨⟨⟨η,g 0 Δ⟩,g 1 Δ⟩,g 2 Δ⟩,g 3 Δ⟩,g 4 Δ⟩,g 5 Δ⟩,g 6 Δ⟩,g 7 Δ⟩,g 8 Δ⟩
§ku(t j q:K):K:=cond (tb t j) (q&&&mx j) q
@oq(t E:K):br t E=ku t 7 (ku t 6 (ku t 5 (ku t 4 (ku t 3 (ku t 2 (ku t 1 (ku t 0 E))))))):=ρ
@lp(t j q r:K)(m:j<8)(u:r<ˉ):tb (ku t j q) r=(tb q r&&(!tb t j|| !(tb r j&&!tb r (j+1)))):=by cs ht:tb t j<;>![ku,ht,zg,pn j r m u]
@os(t E r:K)(u:r<ˉ):tb (br t E) r=ze↔tb E r=ze&∀j,j<8->tb t j=ze->¬(tb r j=ze&tb r (j+1)=zf):=by
 rw[oq,lp t 7 _ r Δ u,lp t 6 _ r Δ u,lp t 5 _ r Δ u,lp t 4 _ r Δ u,lp t 3 _ r Δ u,lp t 2 _ r Δ u,lp t 1 _ r Δ u,lp t 0 _ r Δ u];so[µ,bot];$g:∀j,((!tb t j)=ze\/(!(tb r j&&!tb r (j+1)))=ze)->tb t j=ze->¬(tb r j=ze&tb r (j+1)=zf):=by intro j h G ⟨B,C⟩;rw[G,B,C]at h;\ab h Δ
 co
 · uu ⟨⟨⟨⟨⟨⟨⟨⟨hacc,h0⟩,B⟩,C⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩;rf⟨hacc,λj m G=>?_⟩;match j,m with
   |0,_=>\g 0 h0 G |1,_=>\g 1 B G |2,_=>\g 2 C G |3,_=>\g 3 h3 G |4,_=>\g 4 h4 G |5,_=>\g 5 h5 G |6,_=>\g 6 h6 G |7,_=>\g 7 h7 G |_+8,m=>og
 · uu ⟨hacc,f0⟩;$I:∀j,j<8->(!tb t j)=ze\/(!(tb r j&&!tb r (j+1)))=ze:=by
    ,j m;cs ht:tb t j with
    |false=>\zc (by ![ht])
    |true=>
     rf zd ?_;cs B:tb r j with
     |false=>![B]
     |true=>
      cs C:tb r (j+1) with
      |false=>\ab ⟨B,C⟩ (f0 j m ht) |true=>![B,C]
   ex⟨⟨⟨⟨⟨⟨⟨⟨hacc,I 0 Δ⟩,I 1 Δ⟩,I 2 Δ⟩,I 3 Δ⟩,I 4 Δ⟩,I 5 Δ⟩,I 6 Δ⟩,I 7 Δ⟩
§mw(kk:K->K)(j q:K):K:=q|||((q&&&kk j)<<<2^j)
def ms(kk:K->K):LN->K->K
 |[],q=>q |j::js,q=>ms kk js (mw kk j q)
@o7(n:K)(kk:K->K) (s:∀j y,j<n->y<2^n->tb (kk j) y=!tb y j) (y:K) (e:y<2^n):∀(js:LN) (q:K),(∀j∈js,j<n)->(tb (ms kk js q) y=ze↔∃x,tb q x=ze&x&&&y=x&∀j,j∉js->tb x j=tb y j)
 |[],q,_=>by
   co
   · ,h;\⟨y,h,by ![Nat.and_self],λj _=>rfl⟩
   · uu ⟨x,A,f,a8⟩;$hxy:x=y:=by
      ay (zo).mpr;,j;\a8 j (by !)
     rwa[hxy]at A
 |j::js,q,hjs=>by
   $m:j<n:=hjs j (by !);$hjs':∀k∈js,k<n:=λk hk=>hjs k (by ![hk]);:tb (ms kk js (mw kk j q)) y=ze↔_;rw[o7 n kk s y e js (mw kk j q) hjs'];co
   · uu ⟨x',hx',hsub',a8'⟩;$hx'lt:x'<2^n:=by
      $:=mn hsub';~
     rw[mw,zi,zk]at hx';so[bot]at hx';rc hx' with hq|a3
     · \⟨x',hq,hsub',λk hk=>a8' k (λhkjs=>hk (by ![hkjs]))⟩
     · so[µ,zp]at a3;.⟨hge,a3⟩:=a3;rw[zg]at a3;so[µ]at a3;.⟨hq,ν⟩:=a3;$b2:tb (x'-2^j) j=zf:=by
        $hx'j:x'-2^j<2^n:=by $:=sub_le x' (2^j);~
        rw[s j (x'-2^j) m hx'j]at ν;bq w:tb (x'-2^j) j=ze
        · ![w]at ν
        · \(´).mpr w
       rf⟨x'-2^j,hq,?_,?_⟩
       · ay (zo).mpr;,i;rw[zg];bq M:tb (x'-2^j) i=ze
         · $M':tb x' i=ze:=by
            $hne:i≠j:=by ,hij;rw[hij,b2]at M;\bnc M
            $h:=mf j (x'-2^j) i hne b2;rw[show x'-2^j+2^j=x' by og]at h;rw[h];\M
           ![M,mu hsub' M']
         · ![(´).mpr M]
       · ,k hk;$hkjs:k∉js:=λh=>hk (by ![h]);$J:k≠j:=λh=>hk (by ![h]);$h:=mf j (x'-2^j) k J b2;rw[show x'-2^j+2^j=x' by og]at h;rw[<-h];\a8' k hkjs
   · uu ⟨x,A,f,a8⟩;$hxlt:x<2^n:=by
      $:=mn f;~
     bq hxyj:tb x j=tb y j
     · rf⟨x,?_,f,?_⟩
       · rw[mw,zi,A];rfl
       · ,k hk;bq J:k=j
         · sb J;\hxyj
         · \a8 k (by ![J,hk])
     · $D:tb x j=zf:=by
        bq h:tb x j=ze
        · ef;ay hxyj;rw[h,mu f h]
        · \(´).mpr h
       $l:tb y j=ze:=by
        bq h:tb y j=ze
        · \h
        · ef;ay hxyj;rw[D,(´).mpr h]
       rf⟨x+2^j,?_,?_,?_⟩
       · rw[mw,zi,zk];$hge:2^j<=x+2^j:=by~
         so[hge,↓reduceIte,bot];right;rw[show x+2^j-2^j=x by og,zg,A,s j x m hxlt,D];rfl
       · ay (zo).mpr;,i;rw[zg];bq hi:i=j
         · rw[hi,nz x j D,l];rfl
         · rw[mf j x i hi D];bq M:tb x i=ze
           · ![M,mu f M]
           · ![(´).mpr M]
       · ,k hk;bq J:k=j
         · rw[J,nz x j D,l]
         · rw[mf j x k J D];\a8 k (by ![J,hk])
@m5(q:K):kr q=ms kh [0,1,2,3,4,5,6,7,8] q:=ρ
@v4(q y:K)(e:y<ˉ):tb (kr q) y=ze↔∃x,tb q x=ze&x&&&y=x:=by
 rw[m5,o7 9 kh (λj y m e=>kq j y m e) y e _ q (by ,j m;!at m;og)];co
 · uu ⟨x,A,f,-⟩;\⟨x,A,f⟩
 · uu ⟨x,A,f⟩;rf⟨x,A,f,?_⟩;,j m;so[zs,mem_singleton,_root_.not_or]at m;$hj9:9<=j:=by~
   $hxf:tb x j=zf:=zj (by
     $hxlt:x<ˉ:=by $:=mn f;~
     calc x<ˉ:=hxlt
     _=2^9:=ρ
     _<=2^j:=¹ Δ hj9)
   $hyf:tb y j=zf:=zj (by calc y<ˉ:=e
     _=2^9:=ρ
     _<=2^j:=¹ Δ hj9)
   rw[hxf,hyf]
@o3:∀x,x<ˉ->ae x=ka 9 x:=by zb
@yt:∀x,x<ˉ->x≠0->ka 9 (x&&&(x-1))=ka 9 x-1:=by zb
@x5:∀x,x<ˉ->(ka 9 x=0↔x=0):=by zb
@qd:∀a,a<ˉ->(((a&&&(a-1))&&&((a&&&(a-1))-1))&&& (((a&&&(a-1))&&&((a&&&(a-1))-1))-1)=0↔ae a<=3):=by zb
@o1(ax r:K)(u:r<ˉ):∀v:LN,(∀x∈v,x<ˉ)->(bk ax r v=ze↔∀x∈v,ae (r&&&x)<=3\/ae (r&&&x)+ax<=12)
 |[],_=>by ![bk]
 |x::v,hv=>by
   $A:x<ˉ:=hv x (by !);$hv':∀z∈v,z<ˉ:=λz s=>hv z (by ![s]);$f1:r&&&x<ˉ:=by $:=@and_le_left r x;~
   $b4:∀z:K,z<ˉ->z&&&(z-1)<ˉ:=by ,z s;$:=@and_le_left z (z-1);~
   $hc3:(((r&&&x)&&&((r&&&x)-1))&&& (((r&&&x)&&&((r&&&x)-1))-1))&&& ((((r&&&x)&&&((r&&&x)-1))&&& (((r&&&x)&&&((r&&&x)-1))-1))-1)=0↔ae (r&&&x)<=3:=qd (r&&&x) f1;so[bk,µ,bot,nD,ble_eq,o1 ax r u v hv'];co
   · uu ⟨a6,a1⟩ z s;so[zs]at s;rc s with rfl|s
     · rc a6 with h|h
       · \zc (hc3˂h)
       · \zd h
     · \a1 z s
   · ,h;co
     · $hx':=h x (by !);rc hx' with F|F
       · \zc (hc3˃F)
       · \zd F
     · \λz s=>h z (by ![s])
@nx:∀(ds:LN) (d kU:K),d∈ds\/d=kU->d<=ds.foldr max kU
 |[],d,kU,h=>by
   rc h with h|rfl
   · !at h
   · \³ d
 |a::ds,d,kU,h=>by
   :d<=max a (ds.foldr max kU);rc h with h|h
   · so[zs]at h;rc h with rfl|h
     · \¶ _ _
     · \nlt (nx ds d kU (zc h)) (lC _ _)
   · \nlt (nx ds d kU (zd h)) (lC _ _)
@vf(o c0 c1 c2 c3 c4 c5 c6 c7 c8:K):(ao o [c0,c1,c2,c3,c4,c5,c6,c7,c8]).2=(o-ae c0)+(o-ae c1)+(o-ae c2)+(o-ae c3)+(o-ae c4)+(o-ae c5)+(o-ae c6)+(o-ae c7)+(o-ae c8)&∀c∈[c0,c1,c2,c3,c4,c5,c6,c7,c8],o-ae c<=(ao o [c0,c1,c2,c3,c4,c5,c6,c7,c8]).1:=by
 rf⟨ρ,?_⟩;,c hc;:o-ae c<=[o-ae c8,o-ae c7,o-ae c6,o-ae c5,o-ae c4,o-ae c3,o-ae c2,o-ae c1].foldr max (o-ae c0);ay nx;!at hc;rc hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · \zd ρ
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
@qe{x y:K}(h:(!blt x y)=ze):¬x<y:=by
 ,hxy;$w:blt x y=ze:=by:ble (x+1) y=ze;rw[ble_eq];~
 rw[w]at h;\bnc h
@q6{x y:K}(h:¬x<y):(!blt x y)=ze:=by
 $w:blt x y=zf:=by
  cs w:blt x y with
  |false=>rfl
  |true=>
   ef;ay h;$F:ble (x+1) y=ze:=w;rw[ble_eq]at F;~
 rw[w];rfl
@oo(r:K):∀(n:K) (v H:LN),(bo n r v H=ze↔∀p∈(v.zip H).take n,¬p.1<bz p.2 r)
 |0,v,H=>by ![bo]
 |n+1,[],H=>by
   cs H with
   |nil=>![bo] |cons t H=>![bo]
 |n+1,x::v,[]=>by ![bo]
 |n+1,x::v,old::H=>by
   :((!blt x (bz old r))&& bo n r v H)=ze↔_;rw[µ,oo r n v H];co
   · uu ⟨a6,a1⟩ p hp;so[zip_cons_cons,take_succ_cons,zs]at hp;rc hp with rfl|hp
     · \qe a6
     · \a1 p hp
   · ,h;co
     · $hx':=h (x,old) (by !);\q6 hx'
     · \λp hp=>h p (by so[zip_cons_cons,take_succ_cons,zs];\zd hp)
end Front9
