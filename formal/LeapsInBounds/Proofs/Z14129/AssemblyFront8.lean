import LeapsInBounds.Proofs.Z14129.AssemblyFront
open CC
namespace Front8
open Nat List
open C8 (ah bz ao bl fw co cp cq cr ct cu cv br bk p0 p1 p2 p3 p4 p5 p6 p7 r4 bo kr)
@pe:∀d,d<=8->fw d=up 8 d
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
@mo(d y:K)(hd:d<=8)(e:y<˙):tb (fw d) y=zw (ka 8 y=d):=by rw[pe d hd];\m0 8 d y e
def kh:K->K
 |0=>p0|1=>p1|2=>p2|3=>p3 |4=>p4|5=>p5|6=>p6|_=>p7
@oi:∀j,j<8->kh j=kz 8 j
 |0,_=>by zb
 |1,_=>by zb
 |2,_=>by zb
 |3,_=>by zb
 |4,_=>by zb
 |5,_=>by zb
 |6,_=>by zb
 |7,_=>by zb
 |_+8,h=>by~
@kq(j y:K)(f:j<8)(e:y<˙):tb (kh j) y=!tb y j:=by rw[oi j f];\nh 8 j y e f
@lv(y:K)(e:y<˙):tb ah y=ze:=by
 $h:ah=2^˙-1:=by zb
 rw[h,zm];![e]
def mx:K->K
 |0=>co|1=>cp|2=>cq |3=>cr|4=>ct|5=>cu |_=>cv
@uv:∀j,j<7->mx j=ah^^^((ah^^^kh j)&&&kh (j+1))
 |0,_=>rfl|1,_=>rfl|2,_=>rfl|3,_=>rfl |4,_=>rfl|5,_=>rfl|6,_=>rfl|_+7,h=>by~
@pn(j y:K)(f:j<7)(e:y<˙):tb (mx j) y=!(tb y j&&!tb y (j+1)):=by rw[uv j f,zh,zg,zh,lv y e,kq j y Ω e,kq (j+1) y Ω e];cs tb y j<;>cs tb y (j+1)<;>rfl
§kl(b j q:K):K:=cond (tb b j) q (q&&&kh j)
@nf(b:K):bl b=kl b 7 (kl b 6 (kl b 5 (kl b 4 (kl b 3 (kl b 2 (kl b 1 (kl b 0 r4))))))):=ρ
@lg(b j q y:K)(f:j<8)(e:y<˙):tb (kl b j q) y=(tb q y&&(tb b j||!tb y j)):=by cs hb:tb b j<;>![kl,hb,zg,kq j y f e]
@ux(b y:K)(e:y<˙):tb (bl b) y=ze↔ka 8 y=4&∀j,j<8->tb y j=ze->tb b j=ze:=by
 rw[nf,lg b 7 _ y Δ e,lg b 6 _ y Δ e,lg b 5 _ y Δ e,lg b 4 _ y Δ e,lg b 3 _ y Δ e,lg b 2 _ y Δ e,lg b 1 _ y Δ e,lg b 0 _ y Δ e,show r4=fw 4 from ρ,mo 4 y Δ e];so[µ,bot,zp];co
 · uu ⟨⟨⟨⟨⟨⟨⟨⟨η,h0⟩,l⟩,o⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩;rf⟨η,λj f g=>?_⟩;match j,f with
   |0,_=>\h0.resolve_right (by ![g]) |1,_=>\l.resolve_right (by ![g]) |2,_=>\o.resolve_right (by ![g]) |3,_=>\h3.resolve_right (by ![g]) |4,_=>\h4.resolve_right (by ![g]) |5,_=>\h5.resolve_right (by ![g]) |6,_=>\h6.resolve_right (by ![g]) |7,_=>\h7.resolve_right (by ![g]) |_+8,f=>og
 · uu ⟨η,A⟩;$a:∀j,j<8->tb b j=ze\/(!tb y j)=ze:=by
    ,j f;bq g:tb y j=ze
    · \zc (A j f g)
    · \zd (by ![(´).mpr g])
   ex⟨⟨⟨⟨⟨⟨⟨⟨η,a 0 Δ⟩,a 1 Δ⟩,a 2 Δ⟩,a 3 Δ⟩,a 4 Δ⟩,a 5 Δ⟩,a 6 Δ⟩,a 7 Δ⟩
§ku(t j q:K):K:=cond (tb t j) (q&&&mx j) q
@oq(t F:K):br t F=ku t 6 (ku t 5 (ku t 4 (ku t 3 (ku t 2 (ku t 1 (ku t 0 F)))))):=ρ
@lp(t j q r:K)(f:j<7)(k:r<˙):tb (ku t j q) r=(tb q r&&(!tb t j|| !(tb r j&&!tb r (j+1)))):=by cs ht:tb t j<;>![ku,ht,zg,pn j r f k]
@os(t F r:K)(k:r<˙):tb (br t F) r=ze↔tb F r=ze&∀j,j<7->tb t j=ze->¬(tb r j=ze&tb r (j+1)=zf):=by
 rw[oq,lp t 6 _ r Δ k,lp t 5 _ r Δ k,lp t 4 _ r Δ k,lp t 3 _ r Δ k,lp t 2 _ r Δ k,lp t 1 _ r Δ k,lp t 0 _ r Δ k];so[µ,bot];$a:∀j,((!tb t j)=ze\/(!(tb r j&&!tb r (j+1)))=ze)->tb t j=ze->¬(tb r j=ze&tb r (j+1)=zf):=by intro j h B ⟨l,o⟩;rw[B,l,o]at h;\ab h Δ
 co
 · uu ⟨⟨⟨⟨⟨⟨⟨hacc,h0⟩,l⟩,o⟩,h3⟩,h4⟩,h5⟩,h6⟩;rf⟨hacc,λj f B=>?_⟩;match j,f with
   |0,_=>\a 0 h0 B |1,_=>\a 1 l B |2,_=>\a 2 o B |3,_=>\a 3 h3 B |4,_=>\a 4 h4 B |5,_=>\a 5 h5 B |6,_=>\a 6 h6 B |_+7,f=>og
 · uu ⟨hacc,f0⟩;$D:∀j,j<7->(!tb t j)=ze\/(!(tb r j&&!tb r (j+1)))=ze:=by
    ,j f;cs ht:tb t j with
    |false=>\zc (by ![ht])
    |true=>
     rf zd ?_;cs l:tb r j with
     |false=>![l]
     |true=>
      cs o:tb r (j+1) with
      |false=>\ab ⟨l,o⟩ (f0 j f ht) |true=>![l,o]
   ex⟨⟨⟨⟨⟨⟨⟨hacc,D 0 Δ⟩,D 1 Δ⟩,D 2 Δ⟩,D 3 Δ⟩,D 4 Δ⟩,D 5 Δ⟩,D 6 Δ⟩
@m5(q:K):kr q=Front9.ms kh [0,1,2,3,4,5,6,7] q:=ρ
@v4(q y:K)(e:y<˙):tb (kr q) y=ze↔∃x,tb q x=ze&x&&&y=x:=by
 rw[m5,Front9.o7 8 kh (λj y f e=>kq j y f e) y e _ q (by ,j f;!at f;og)];co
 · uu ⟨x,hx,A,-⟩;\⟨x,hx,A⟩
 · uu ⟨x,hx,A⟩;rf⟨x,hx,A,?_⟩;,j f;so[zs,mem_singleton,_root_.not_or]at f;$hj8:8<=j:=by~
   $hxf:tb x j=zf:=zj (by
     $hxlt:x<˙:=by $:=mn A;~
     calc x<˙:=hxlt
     _=2^8:=ρ
     _<=2^j:=¹ Δ hj8)
   $hyf:tb y j=zf:=zj (by calc y<˙:=e
     _=2^8:=ρ
     _<=2^j:=¹ Δ hj8)
   rw[hxf,hyf]
@o1(ax r:K)(k:r<˙):∀v:LN,(∀x∈v,x<˙)->(bk ax r v=ze↔∀x∈v,ae (r&&&x)<=3\/ae (r&&&x)+ax<=11)
 |[],_=>by ![bk]
 |x::v,hv=>by
   $hv':∀z∈v,z<˙:=λz m=>hv z (by ![m]);$f1:r&&&x<ˉ:=by $:=@and_le_left r x;~
   $hc3:=Front9.qd (r&&&x) f1;so[bk,µ,bot,nD,ble_eq,o1 ax r k v hv'];co
   · uu ⟨a6,a1⟩ z m;so[zs]at m;rc m with rfl|m
     · rc a6 with h|h
       · \zc (hc3˂h)
       · \zd h
     · \a1 z m
   · ,h;co
     · rc h x (by !) with hle|hle
       · \zc (hc3˃hle)
       · \zd hle
     · \λz m=>h z (by ![m])
@vf(i c0 c1 c2 c3 c4 c5 c6 c7:K):(ao i [c0,c1,c2,c3,c4,c5,c6,c7]).2=(i-ae c0)+(i-ae c1)+(i-ae c2)+(i-ae c3)+(i-ae c4)+(i-ae c5)+(i-ae c6)+(i-ae c7)&∀c∈[c0,c1,c2,c3,c4,c5,c6,c7],i-ae c<=(ao i [c0,c1,c2,c3,c4,c5,c6,c7]).1:=by
 rf⟨ρ,?_⟩;,c hc;:i-ae c<=[i-ae c7,i-ae c6,i-ae c5,i-ae c4,i-ae c3,i-ae c2,i-ae c1].foldr max (i-ae c0);ay Front9.nx;!at hc;rc hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · \zd ρ
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
 · \zc (by !)
@oo(r:K):∀(n:K) (v C:LN),(bo n r v C=ze↔∀p∈(v.zip C).take n,¬p.1<bz p.2 r)
 |0,v,C=>by ![bo]
 |n+1,[],C=>by
   cs C with
   |nil=>![bo] |cons t C=>![bo]
 |n+1,x::v,[]=>by ![bo]
 |n+1,x::v,old::C=>by
   :((!blt x (bz old r))&& bo n r v C)=ze↔_;rw[µ,oo r n v C];co
   · uu ⟨a6,a1⟩ p hp;so[zip_cons_cons,take_succ_cons,zs]at hp;rc hp with rfl|hp
     · \Front9.qe a6
     · \a1 p hp
   · ,h;co
     · \Front9.q6 (h (x,old) (by !))
     · \λp hp=>h p (by so[zip_cons_cons,take_succ_cons,zs];\zd hp)
end Front8
