import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109343__k10


lemma lLC {α:Type _} {a : α} {l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma fUN {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a b : α} {v : β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀ a,β a} {a : α} {v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma lMMp {α β γ:Type _} {g : β->γ} {f : α->β} {l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma lGD {α:Type _} (l:List α) (d : α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def q3 (gs:List Gate) (w:List Bool):List Bool :=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':List Gate) (w:List Bool) :
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:List Gate):∀ w:List Bool,
   ∃ t:List Bool,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:List Gate) (w:List Bool) :
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
def Ok (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α) (S d : α) (j : ℕ) (h:j≠L.length) :
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:List α) (S d : α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:List α) (S d : α) (k : ℕ) (h:L.length=k) :
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n : ℕ} (L:List (Finset (Fin n))) (g:Gate):Finset (Fin n) :=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n : ℕ} (l:List ℕ) (F : ℕ->Finset (Fin n)) (i:Fin n) :
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n : ℕ} (L:List (Finset (Fin n))) (g:Gate) (i:Fin n) :
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅ :=
 q71 _ _ _
def zb {n : ℕ} (gs:List Gate) (L:List (Finset (Fin n))):List (Finset (Fin n)) :=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n : ℕ):List (Finset (Fin n)):=List.ofFn fun i:Fin n => {i}
def q207 {n : ℕ} (x y:Fin n->Bool) (L:List (Finset (Fin n))) (w w':List Bool):Prop :=
 L.length=w.length/\w.length=w'.length /\
   ∀ j : ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n : ℕ} (x y:Fin n->Bool) (gs:List Gate) :
   ∀ (L:List (Finset (Fin n))) (w w':List Bool),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n : ℕ} (x y:Fin n->Bool) :
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def vg (g:Gate):Gate :=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F : ℕ->Bool) :
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg]
lemma jd (gs:List Gate):∀ w:List Bool,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bool ℕ
def ze (w:List Bool):Stat->Bool
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m : ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m : ℕ):List Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m : ℕ) (ins:List Stat):Option Gate × Stat :=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
lemma q151 (op:GateOp) (m : ℕ) (ins:List Stat) :
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ko, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [ji, Ok]
   subst g
   simp
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp_all [wr, Ok]
   subst g
   simp
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m : ℕ) (ins:List Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins) :
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:List Bool) (ins:List Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s) :
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n : ℕ) (acc:List Stat × List Gate) (g:Gate):List Stat × List Gate :=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n : ℕ) (gs:List Gate) (acc:List Stat × List Gate):List Stat × List Gate :=
 gs.foldl (qa n) acc
lemma k4 (n : ℕ) (g:Gate) (gs:List Gate) (acc:List Stat × List Gate) :
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n : ℕ) (pre post:List Gate) (acc:List Stat × List Gate) :
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k : ℕ) (d:Stat) (gs:List Gate):∀ acc:List Stat × List Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k : ℕ) (gs:List Gate):∀ acc:List Stat × List Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m' : ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:List Bool):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y:List Bool) (w:List Bool) (acc:List Stat × List Gate):Prop :=
 acc.1.length=w.length/\∀ i : ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n : ℕ) (y:List Bool) (hy:y.length=n) (gs:List Gate) :
   ∀ (w:List Bool) (acc:List Stat × List Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
def qd (n : ℕ) (b:Bool):List Stat :=
 List.ofFn (fun i:Fin n => Sum.inr (i : ℕ))++[Sum.inl b]
lemma kp (n : ℕ) (b:Bool) :
   (qd n b).getD n (Sum.inl false)=Sum.inl b :=
 z2 _ _ _ _ (by simp)
lemma q159 (n : ℕ) (b:Bool) (y:Fin n->Bool) :
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fin n => (Sum.inr (i : ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n : ℕ) (y:Fin n->Bool) (b:Bool) :
   List.ofFn (Fin.snoc y b:Fin (n+1)->Bool)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n : ℕ) (gs:List Gate):∀ L:List (Finset (Fin (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j : ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j : ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j : ℕ) (h:j < m) :
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n : ℕ):∀ j : ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fin n->Bool,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s',s'+1<=s/\HasCircuitSize n (fun y:Fin n->Bool => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fin (n+1)->Bool,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fin n->Bool,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fin (n+1)->Bool))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fin n->Bool,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b :=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:List Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this

def wmap (n m : ℕ) (π:Fin n->Fin m) (w : ℕ) : ℕ :=
 if h:w < n then (π ⟨w,h⟩ : ℕ) else w - n+m
def jt (n m : ℕ) (π:Fin n->Fin m) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m : ℕ) (π:Fin n->Fin m) (C:Circuit):Circuit :=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool):Prop :=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w : ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m : ℕ) (π:Fin n->Fin m) (W W':List Bool) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m : ℕ) (π:Fin n->Fin m) (gs:List Gate) :
   ∀ W W':List Bool,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m : ℕ) (π:Fin n->Fin m) (x:Fin m->Bool) :
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m : ℕ} (π:Fin n->Fin m) (h:(Fin n->Bool)->Bool) (s : ℕ)
   (hc:HasCircuitSize n h s):HasCircuitSize m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n : ℕ) (p:Fin (n+1)) (x:Fin (n+1)->Bool) (b:Bool) :
   (Fin.snoc (fun j:Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
       Fin (n+1)->Bool) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n : ℕ) (f:(Fin (n+1)->Bool)->Bool) (p:Fin (n+1)) (b:Bool) (s : ℕ)
   (hdep:∃ x:Fin (n+1)->Bool,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fin (n+1)->Bool,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HasCircuitSize (n+1) f s) :
   ∃ s' : ℕ,s'+1<=s /\
     HasCircuitSize (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HasCircuitSize (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fin (n+1)->Bool,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl : σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fin (n+1)->Bool,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fin n->Bool,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h'
 have e:(fun x:Fin (n+1)->Bool =>
     (fun y:Fin n->Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fin n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''


def fix {n : ℕ} (f : BFn n) (p : Fin n) (b : Bool) : BFn n :=
  fun x => f (Function.update x p b)

def depends {n : ℕ} (f : BFn n) (p : Fin n) : Prop :=
  ∃ x : Fin n → Bool, fix f p (!x p) x ≠ f x

def nonconstant {n : ℕ} (f : BFn n) : Prop :=
  ∃ x y : Fin n → Bool, f x ≠ f y

namespace Leaf927
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s) 36 j
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NN HT : Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  bsr (HT s) 32 (hk zs) 24 0 (NN s)

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN HT PT : ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NN HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def rows_I : List ℕ := [1, 1, 2, 3, 3, 3, 5, 5, 6, 6, 7, 7, 7, 8, 10, 10, 12, 12, 14, 14, 14, 16, 18, 18, 18, 20, 20, 20, 20, 20, 24, 24, 26, 26, 26, 32, 32, 33, 33, 33, 33, 36, 36, 36, 37, 37, 37, 37, 40, 40, 40, 44, 44, 44, 44, 48, 48, 48, 48, 56, 56, 56, 56, 64, 65, 65, 65, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 74, 74, 76, 76, 76, 78, 78, 78, 80, 80, 80, 82, 82, 82, 88, 88, 88, 90, 90, 90, 9, 17, 34, 11, 19, 35, 13, 21, 22, 38, 15, 23, 39, 9, 11, 42, 13, 28, 15, 30, 46, 17, 19, 22, 50, 21, 22, 28, 52, 84, 25, 28, 27, 30, 58, 34, 96, 35, 41, 49, 97, 38, 52, 100, 39, 45, 53, 101, 41, 42, 104, 45, 46, 60, 108, 49, 50, 52, 112, 57, 58, 60, 120, 96, 73, 81, 97, 98, 75, 83, 99, 84, 100, 77, 85, 101, 86, 102, 79, 87, 103, 73, 104, 75, 106, 77, 92, 108, 79, 94, 110, 81, 84, 112, 83, 86, 114, 89, 92, 120, 91, 94, 122]
def xs_I : List ℕ := [0x92495e73b8444f8f0a132be7d800001ce770000f1e000001cfb, 0x38e38cf83c0889091782ee6f9e71c719f0780000000701dcdf3c, 0x124bf0ffc0113c7f015f4f8fe00007e1ff800078fe003e1f1fc0, 0x3f03ff2108bc3f9023e40ff224fe07fe0000787f0007c01fe000, 0x3ffd204a513fd02243fff504c97ff80000007f800007ffe00000, 0x24924a94a67ffffffe0888491200000000007ffffff800000000, 0x3fffffffffe2224488100000007fffffffff8000000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 3 => 0x18
  | 4 => 0xd0
  | 5 => 0x435
  | 6 => 0x810
  | 7 => 0x433
  | 8 => 0x45
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 3 => 0xfe42df92f9583a29e71a8c93e65eda2ddd8199d8db33249ad1f91fa6c4219f57c244cf5bbf294f24bcb92ae3b03bbfc99e406697944f6f3392ecb2758e07fb026f0c5b1d6d83f835595cea2451c1b00d4990f7a947ee6c923c8da8ef1001e9a2
  | 4 => 0xff5385d7fef789f2fddd9632fae087befab42c6af96d6493f8dce182f55cb8d4f472a3f2f44a6ce4f3d47ddcf38d587ef1fb2292f12b1d4bf128d1ccf072136bf050e7e7ef8c5767eee07f0eeed900ebedcbe430ecfb9669ebef7068eb456b02eb337c13e99eef31e9240df9e8458cfce2961afde2870bcce07ef0c1e0692612df96bf5fdf140688dc220039db809497db0da734da8f9f9cda20326fd9d3ed36d9a306ced76440acd5e2cf86d2c3a063d2c04a24d00042eacf564a1fcea837a3cc8d08e8cb4eaa6ec9bc2303c7e983bac78212bec6b347bec66839b7c5e5c93dc5b07956c56e32afbc259e51ba9eed8eba3a11fdb95ea89db8ae4c51b85a7035b796b260b6432866b5e82b9bb5b9e264b546a8c5b3ea700bb2d94cd2b29e622db0db80c4b02e3decad6e9443ace1c3d3ac237977aad79142a9eb2ab0a86bf21da7f31280a3eac54aa1d9cfe9a01e68459fe472c99f5742dc9f2b3f199b747e9a999804df998cd5d399069a9e98daa86396da8c6f94a6f44391465701911247ab90611eb68f11b3878dcc2a118db28de68c595b928b5580548b4a54568a1a62e78a068bb789a16e5d886319c7868b916c8661c57e85e59fe9842a17c0842218088229196f817d0e0b812bd2557f67b8b27d177d067cba5eb279bb825378f0a199787a76eb709f87e36fc965df6f55ac846f3ffcb76f3722ac6cd4c70a699f15cd6937dfb668c054246751f93764bda3bf6202b2a0614dda7260f90b3e5feab5cc5de4507c5d5a535259f153a359f0546b58e954ff57d6088d57ae08ed5620932d55f30c0755f1615353d8650a5246e7fd4f5281404d69756f4d2baff54c19d3544bc624874bad1e304b2cddf44b07a52b4816133d4536c31643861f8e41dbd6e3412fb35440aad0eb4090a3b23f0845d43d74449c3d060ab23c8da8ef383a88323834a704343c49d333a782313203a750307325273002bbf82e5a9a732dc354e82daa38f12be0942b2ac6e4bb297f107826d4e22125d001e225af71d02413e6342323d3d821cba75f215b916e2006319c1f0217cd1dc0dffd1a261a6c18c8a29e180ad083171e838d1618452712a41da5105d10950eeab43d0e6c2f680c1adafb0be1db1f0a42473308d0446607a68a3e04d705f603e314f80376fcab010eafbe
  | 5 => 0xffea1da3ff78f9ffff56ee23ff1ed41ffefe4b6ffefc83ecfe962172fe659c00fe1d1b77fdb75a37fd9d4e48fd9b0f75fd220c72fcf1ac4efcbee80dfc833e10fb9d9b91fb540265fafc3d24fae3a9f4faa6a27dfa9e30e6fa770ebafa0ff468f9ff522af9d93ba7f9a63afff970a65df9632138f93985dbf8ec7256f84c18faf805c598f7c55aa4f75827fcf6737c7df5e05f6ef5393903f528c101f4f76f74f4d9d48af4ce1032f373ea58f33f62eef31003abf2a4a25ef26c9cfbf23be31ff2202d3df1fa6100f19a0151f152a93bf11dfc06f1128739f10b7d4ff0a1f212f07a7bd1f00ebc6deff6bac4efd238adef8f8151ef284379ee97c8a3ed8f4dd6ed847db0ed275956ece2779cecdf04ccecdb2109ec67109eec617068ec05a18eebe30deaebd56bb7ebbc0715eba6da3deb8c7d34eb6ded1eeae11719ea43545fea1bd7dae9ee7bc7e9bf9b7ae9716c39e93bc81ce92e3495e8dbc72de87cf3fee86b954be8608a74e835ba28e7e7b6fbe7e6b6eae7bf7fede7643177e74990e5e7111f45e6b78448e64a7de1e5f2da2de5db19d9e5c6efdde5c17670e5370a7ce4eaef62e4a03591e4a03054e4156fabe3f8dda5e3c5faf0e31ec07de30949aae2f74222e28ded11e25277eae24e13f4e2131b21e1c8b17ee140f739e13fb988e13bbb0ce136b524e125285fe0d86c0be0c8a2a0e0c04854e0bf6319e02c7be3e0283977dfe6e82bdfe11337df60854bdf415eb9df3bd5a9def676a7deba7e0bdea88f1cde844a53de2ab574de261e0bdde50ba7ddd9365fddc1b811dd14023add132835dce8cda0dc4c0fbbdc2ae437dbacc681db6653b7db3bd910daa59fcbdaa3a10cda476e34da3655a8d9d770e3d9d48c52d9acaedfd99a311dd9794142d95e5893d93ba676d92b3e13d8c2d605d8af84c8d8a8f0f9d8a2e4d8d8834064d82ca25ad8279880d7fd8d87d7fb215bd7d85e4bd78a4ab4d73ab07bd71f6752d70b7823d62ddfcad5febb86d5fc1ed5d5b6bc8ad5a3fcc9d4fccad7d4cb1a27d3f403cad3de391bd3b27f90d38de3b8d33c7ed1d33bd97bd310d3a5d30bd268d2b762c8d2891991d2278076d135694dd12ae2bad11bc125d07ab82ad019e7e2cf971342cf1ebc58cee67410ce82ba3dce7dceeccdcf5129cdac82b7cd954578cd8d0cd2cd7dfda1cd1819d7cc58ed11cc432262cbbc6803cab5caa8caa5b1e4ca9716c0ca904573ca8db134ca3e399ac9da2366c955577dc916253bc8e330f2c89ef3a1c878c0bbc7c8d19dc75ce4ddc75c6d6dc7523132c74a4882c679199cc6774cfec638b36cc615d219c5d0a7ddc597bdedc5445a29c53c009dc5172444c4db9e12c4d432c8c4b263c1c46cbc71c465deb6c435570bc42affb3c425e586c40dd324c26f7cb7c2485dbcc23d8122c21a2c50c1f52a48c1584a3ec12e08aac117ba4dc06e2814c0409166bff764cfbf82b292bf26eaf5bec3bd77be5b736bbd9a3873bd8d8b91bd783290bd659042bd31360cbd09bbaabc4dc3f6bbb318f1bb7afdc5bb566e16bb256efebb08918abaf725c7bad9cc1bba9c4e57ba5abe2eba4d3bf4ba11cd50ba021e5eb9dd4cc0b9dc4025b987af1db91456c5b85a7035b856b4a3b8455124b80d46c3b7d2ae5fb7524434b6ca9771b6459c43b6207cf9b60d1b7cb5fa13c0b5e3bc3ab5d50b71b55133eeb4f7834cb4aa9fb3b467c92fb3f9f733b3d41e5fb3418c87b2e64c50b2790493b233bf8cb1d13e5cb1662988b153eb3fb145d079b10c66ccafdcb4fcafb26254afad74abaf749990af6bff89af5593aeaef49039aea64422aea4f9deae35ed55ae1691d9ae140097ae084343adf0cd11addd6e3dad969f4aad2a9eecad1a82f1ad0204ddacfecbe7acd3bba6abfad130abcf833eab55dde4ab419a47ab3357abab3183e2ab24109aab0955f3a9d9d2daa9b83b6fa9b837f0a98ddd5ba95d3ea4a879dd7fa868b586a82a845ca80d5655a7f31280a746d04ba740559ba73262a7a71c9026a68308a3a6396fe2a60689f8a595df63a5680d13a555ef1ea538a4eda52b1bb3a489e639a45093cda3f9d53aa3ebbb99a3c59045a3584d50a351620aa35070b4a2a891d6a2714ad5a2453fa2a234707ca21d24b6a1f5b35aa1c93ea1a1a65eb9a1a2ffbba0f8c251a0e3a74ca0d9870aa056d6dca03d9a9aa01c84f49fc46c5b9f86d6a99f5008989f4c18359f31ff039f3046df9f2237349f0cebc29ec268449e9b7b7d9e70b1549e5e79669e4ca44b9e264eec9dd03ea79db897f49d603db99d1017539cb57d149c830ed49c0b3aeb9c018a539bf93b6b9be6f7049be105269ba1d1be9b6825899b584be09b4a24d89b3d13f29abc60a59aa86e149a51527e99f75c559955bb14993cbaba992c575d9928be799914e7189901e74f98d1d2b298ad9da89882f62e982cb07697f86f7497f7297597f223b09799ba73977a8630975fd853971a6b4c9709a4f196b18d9296b075a99628b05495f2e1b295ad986b956a111e954ee2f2946e073e93c1c48593c0729e93937b4e9344552b931283ed92cc55e592a0522291be46ac91356b7390ee78939085820490611eb6905083ee90351d33903182438f74bfa78f4963148ee1b71f8ed465738eb5698d8e2d51138e00c2418df465b18dbefd018d4d24c68d1f9ee58d0d17e88cddada08cd0c1be8c93de9f8c7bada78c4fbb6c8c1925678bf6801d8bf155368b41dbce8b342c9f8b1c3caa8ae263728a9b56348a7718398a5e6ea18a5aaa9a8a4f9f788a4e34b18a3311cb8a2b52ce8a233eb189fc671089dd1d4c890c65c888ea737088751ecb887290e5881c074c877b487f875da5ab866b706f865a0631861c9c0786070fed85e81c4d85ca3ec9858b83fd853c2d1285006cae84f2555f84b5a3eb84b52d0d84a2ef6d84875ab4847f920a845683288415c9e683dfffe983d631bf83cd24c283493e4a827bdb7d821d3bce81d53c5e8196caaf815c0f2981355def8127a0ef80c5cc28803c4c4a7fac7f0a7fabbd277f825d617f5671797f18cc9a7eca935d7ec647c77ebf675f7ebe8c317eb74db77dfb8e3d7d7b9ec07d72426e7d6f21027cec43fb7cc5ecfc7c7e55367c73b2ff7c07523e7bd82cd07bb1e0947b58108b7b43f1027b0707977ae7555b7ade3d017a8c5ee67a2039057a08a55c7a00a47579cfac6a79a377a9797fdab87970cb87795afd2c7931709678bbfece77db60dd77cd740077b842177798cc0577898826774c2438767e29ad764d077a761a429b75e0880775cfa18875c04bbb758b4a9174a0e55e7480e3e1745b2a047457fee373fe2db473f4a16773bf4a60733fdddf7316138772fdc25072ae0a92721b923f71f73dbb71828341715c9fd07109f22a70dc91be70c80e5c708cc689708c900f707cfea27041bd3d703f6b3d700a3c416f1def4b6e8fe78e6e3f2b6e6e2d363b6e17b0e56df990336d30955c6d2c32516c5912696c342a8e6c22c42a6bef89f46bc89e736b7501706b5ce7c26af81c416aedb0356ab63eca6aa5c8366aa389636a9339de6a11d6e969250384688df2086861bbe2685c7c5367fc152167bc37b367abb63d666b9b2665b55a8e650f814264e880cd64b23aba642e8e8264149aec63ec38f66394d46b633e78e862c9a6d962b50fc062ac35b562a245926241b2f162386a296216426f61cb8d0e6153bb1f610586fe601077df5f92a0bc5f80e9c95f5d286d5eb3ee1a5e6bd2795e67e8745e5d030c5e2c52275e164bfb5e1310b05d20b5815d17365b5d1428d65d107f675cacf2bf5c7e7d9f5c35672d5bd77d015bb6517d5b96d75d5b9679b85ae7a35d5ac70c405ac057b45a49b22b5a3e6a815a20c8fa59f8512459f153a359e77eba59b9e134590e1b7c58ba118a587b58975863f8f2585e87ec57cbb8df5764428857635b74576124935754d9fe5692bdf35657e181564da5965646cd5e556ba52a54c2ed7b54528a00544a35d35423ebeb53c747835391f1de537bac4a536e650a536619d0530f5e0c52fd37a552f1d20152cf16ff52c9dd1c524286af523c9cc651b46fcb51793c9f515963855137889b51067789505d1659503d19235009c9ac4fb4c8ef4faacc094f98da504f78b6144f5844b64f442ff04f0a11b94e4a435d4da504fc4d95cda14d6685c34d6666ac4d6567744d1754c44cba5f6d4ca80a8f4c793b954c5e68084c49d8a74c3068804c28c8ac4c234d674c0866a84bb7877a4ba9eab04b8cc4414b4b1b964b231bf64b0cd5174ac76ec149c30c8d49ac45f049681f104966745c4945192849344fa249219be148db42514849196e484619be47eb24f747b4d87c4783589d474d781347282a6946dfead146b3072f4697b1f84667dfd545cb4ff34534a957448067184469cef043d13af943cb838e4333ac964332e7d6430d39324300cd5542c7944942ac76b7424334ad419b0ac6418fef1141655d664160039e40e9fddc40e8532840de887840d3994640b5efb64044f8bf402e09383ffc9e153fe42b6b3fc2e6343fb730403fb340843f8ee65d3f66a3a83f3b37903f2fec7f3f2231393f0fd0dc3e7cb8343e2909f93d4436443d37a1a03d35e1683d08af8b3c84d2c53c63748b3c49b5993c20efed3bb9966e3b8b26463b5a72f53b2c7d903a9586c03a86778f3a01e44b39ce746b39c6d9073994955538c38fa43894cfd9389172f83822a1ca381a33cf37f4e0f637d7a8ce37962b22378ff3313789c52037871a8036bd165c364cdd6435dfba0435c1a8a235bdac393570d60c3564239735136fbe34dbee7c34a4c65d3493027e349223ee3482647e341fe3f43405b6bb33ad11be33a78231339d9fd8335268c532e77c5432db35af321f9e3231dae5a931ad489c31a2729130f7316f30e957a530e8aa533056b6813002bbf82fd318ae2f601bde2f42e2432ee6bfbc2e8daa822e658b442e27e5b22d9e1cb52d6ebe712d48d8952cfb5e9f2cca546c2c8d6c272c84cd3b2c45460f2c3440d12c28a6162b4bc5362aeb58fa2ae242242aba03fa2a9a68212a46a2302a45572829e644a8294e40ec29272d82291363ed290e734428c9850028ad3c07280ee03827b15cdc2770f3322755b5e2274ade71273f920f271c953a26ee015726eccaf326d8b626267c2fc32678770925fb734225d6f666259f7b9324db284d24c4123324abca6d247de3a123e8383023550255234e1631232b98d92322d74f22e53f1322a695292262006c225f36952258f2af22021e2121cfad7c2153b8a4213867f1211f4bfa20dc828d200ad0361fe2e67a1f817e811f7cc06d1ecb67341e437c151deebb631dd29c6a1db72eed1d65e87a1d5094ac1d019c721cf72d9b1cf423811ce1ad331cc38a5c1ca2fce41ca2a5a71c4faf5d1c41168b1bb1d0391b6b76521b63aace1add706d1a65e9ac1a5932e31a4d445d1a49f52a1a3dad1a1a22bbbc1a1cd313198df50919735e2219518c48194514eb19447051192a89db1926cddf192484d918a3b38317d3d693175020101707447616d7860016c2e99a169adb021698e6e11668462916327e1d160fe02615c2bbcf157cf59815715b4115590cc81531961914d6c46714d0a4771446833714250a14140437eb138a7b71137b44a512e753951291102412772ad611a2dfa111896e20113ff3ae112d16a7107835c61059dbf810587da50f4db9900f2d4e180f18c2f00eab79a90e5b64630e0d87c90e0910550df70f050df222480d4614880d23ad0b0d112bfd0cd09c4e0cbf63880c5283430c3db5a70c3caba40c17863b0c0eb5c80bde3ce40bc513400b956e820b83d1db0b7fe38c0adc141d0ad8b8950aa6bc000a51bd530a22be1509f3bc88098d583009816abd09531b2108b7d1d208481aec082a926c0816fc48080c667707c8b3370789479e077dbb530770f7a5068dec9d064a555f06038ec205fbf4f905ad34cb0582b9e8053660e004e12f960495d4b3046c04340422e53a03bf947303be86c50301c25802cd52ee025fc74602157562018df81001124a1d010f36fc00c8ec8c00257ce4
  | 6 => 0xfff0c113ffc79647ffbd02a5ffb1bea8ffa86e8eff691016ff534fe8ff3a96c2ff3a2644fefb29bbfef8e4dffef3628bfed6f73efecb5e6cfec4e5d4fe827461fe816d41fe512721fe410262fe1bcf04fde9c3bafdd13301fdccd663fdc6d057fd97d119fd7cdbecfd1e2234fd19eff9fd12c6bdfce4ac61fccc16dffc592da4fc1a6138fc09d208fbfc0868fbe0b23ffbad63a6fbaba020fb946da2fb907124fb81797bfb4b06f2fb3dc63bfb0e794efafe5aa2faf2ce57faee8bbafaebf889fa33dc3afa29363af9e30ca0f9d93ba7f9d567ddf9bf6863f9b3668ff99335fef978a1c6f97107fdf913b762f9047999f8f7ccecf8b94e0df8a6e0a1f856429af80ae7b7f802eecaf7ef46b4f7ebaa4bf7e11738f7d3ee78f7c55aa4f797f83ef734a777f7316ac1f72fb29df72d505cf721a2f2f7185154f7125813f70bcf9af6e948b6f6d52eb4f6d30eedf6c79b4df680b84bf676d55cf670d842f6701d12f6596d71f64265f2f641b24af63f703df5bd26bbf5b803b2f5363b03f52d176cf4f732eaf4c4a8f6f4c48c3ef48b0e0df48a625cf4844a00f475a87df43dff90f4132008f40a7537f3f27e74f3e662c2f3e1fb82f3901205f357b79ef33f0cbcf30dee18f2ee0d08f2cdf2b3f2934169f267e975f235e6c1f21106a7f20e3e30f20b347bf1f6c813f1bd7b8cf1922e80f12bc31bf11dfc06f1126151f1105d2bf0fcd23ff0fa8092f0cd7b70f0ae3af6f0ad0966f0a48204f0a4269bf09828aff033fb16f01bc824f006d723ef62d0baef2bce81ee71502dee58bcfdee3403abee1bb586ee1343efedf24d70edc444beed746533ed653e28ed4e4eb0ed37654ced1b4e08ecae98e4ec8a869aec43eb21ec3d96cfec1cc52fec18c28debe9adbaebc419f3ebc1bab9eb9f40c2eb9a3a74eb991d8aeb7ad8a1eb3a6dadeade8600eadc3a7aeaaa8defeaa99d75ea74696eea4894dbea469c1aea049935e9f74e39e9f53d44e9e83f08e9ce48f4e999719be9557277e913b295e901b59ae8ce5112e8ae4c0ce89e2f81e8712a0de86c827de8608a74e8433c48e843233be830ee01e818fe47e7e89e23e799c790e784cb63e7742b65e754d8fbe72931e6e71bbd67e7111f45e6f38962e6ed7989e6a95a93e6948d66e6948bbfe68516b4e6834863e6809ecde619b567e5f0671ee5df590ce5b0f628e595bc69e5954046e59522bbe56e008fe565e5e8e5367643e52c89fbe5162ccbe513822be50f145ae4ea3433e4df7210e4934a5de4930f0fe4809058e473ac05e421685fe41bcc19e3f47e59e3d99a7ce383cf76e3368072e31b949ae2e78da8e2e1cf30e2e0dcece2d9fa85e2c0b37fe29d5682e20cdbace1f694cde1c89213e1bb56b2e1b4c288e18165abe16a6e52e15a8ea0e154c935e12c1826e10460dfe0e9df2ee09c6c5fe099078de08fe998e07de4a7e05417d5e0503412e04739ece00b5b97dfc6e80fdfa3824cdf678dcbdf5820f3df4a7ec0df3286c1df311a1edf2fd974df01903ddeff7afbdede3881dea32800de9e9832de7e9d89de615e04de601ba9de5a1526de3654c3de067babddd45d50ddd0f470ddb86768dd90eae3dd8c484ddd82499edd638ed0dd171f12dcec8389dce67f42dce4896adcb0db25dca3479edc6152a5dc50da36dc1a2687dc16e49cdc026f24dbf39be1dbf20707dbd59d7ddbaacd31db6fa05adb5bc9f3db331134db0cce9bdac08f06da7c1a63da7b286fda397573da38d2d7da2c9751da11f897da0feffed99fcf8cd996366dd967ed36d95b017bd92cf463d924ca1ed8f3289cd86131b6d860026bd84008ded81e4b2bd81c1fcfd7c42e47d781c91fd7802f06d771ad24d76df0aed7667984d717c8eed6e2c7f1d6dc4300d6da6c23d6b6b975d6aca5ead693d386d664def3d60efceed5f7011bd5f5d42ad5c78af3d5a3fcc9d59016f5d5882e2ad571ae2cd55dcc21d555af94d53dc487d52d0816d4e16986d4b0ce15d49a3b68d43db5a9d4355b5dd4347622d41ee134d41aacadd3c61bb8d3587a2bd2d59854d2b671c2d2b0e8b2d2afddaad2a35624d2797129d26b89b0d2544c75d1a2e367d17a3375d157fc3bd14e4968d136cb1ad0ff191cd0eba401d0744360d068c6e7cfba1287cf9ff740cf88f3e4cf6eec2bcf49e577cf21d98acf1ebc58cf0f1007cf03f385cee345facee16dbbceb66d83ceb0ec19ce7b11c6ce77a568ce1ab2d4cdbc813dcdb335c2cdab68b1cd4dfcc6cd499f5bcd369d1acd0f4426cd052da4ccd36b9cccb0b97fccab6858cca0511ccc97617ecc8cc9e3cc37e90ecc2497d1cc1e0402cc17f7e1cbfd9972cbf8536dcbda8739cbcf5de0cbbf9475cbbeb61ecbbc6803cba24bdbcaff5dbdcaddda00cabb4deeca947a5bca808b2cca7643f1ca75f318ca4c5ffdc9d13c0ac9a7c3f3c9a2f2d3c946b1a6c92bcf93c9190fd2c8d5259bc8c4a55fc89ef3a1c871dde0c8586fadc8402d30c83ed6fbc8130990c7e0f125c7cd561dc7caba68c7700ea5c7453be7c6b0ec84c6a63988c6a3b856c6864c62c685e6aec632cae5c62c75d1c5ffaddec5f8fbf1c59c937fc59c91a0c55e66b0c53f0f8dc52182ebc515a2c6c4d432c8c4a990c2c49122f2c490d42ec465deb6c45d3cb4c44a4a69c430d4d8c418f2dcc3efcb33c3e51e55c3d51dabc38efaebc386d18dc36459bbc34b2dacc323942fc31cbfe2c2f47f5cc2e57473c2cf5020c2bdb398c293cf61c277a020c26c7d8dc25b8719c24ea5a6c23360eec21ce774c21142a7c207dc1ac1f52a48c1f2e1f5c1c2644ec12195c0c0f310aac0efe41ec0e753b5c0e3695cc0d0b51cc0d0045ec0b97ff0c0adae5fc09aee9ec0743008c016feb5c01342f3bfd5061fbfce001abfc9b61fbfbba371bfb8356bbf5c83f9bf4773d4bf317b0cbf15d5cbbeac0e26be8b3e20be693654be2addb1be18a17fbe156f23be0d4122be07c57abe02c43dbe017cc6bdd614a2bdca2336bdc275dcbdc03d4ebdb34ca3bd790e03bd50477cbd428ac8bcca6a86bcaddf05bca7dc01bc93549fbc8b3844bc72f376bc5843fbbc1406aabc12b2fabbf57754bbb3becfbba7c61bbb3de4a6bb256efebb0c4dd2bae70560bae1c228bad1f7e6bad18076bac91297bac7443bba9debbaba9b2ea6ba8a0d41ba674996ba3a800eba390a3fba344f4fb9cefa15b9c9134fb974c0c1b96583a8b922e8fab918abb9b90d3971b904f2bcb8b96d32b8b113a6b8aed495b88c374db87eb81fb8725ad7b850b11bb84945d1b82776cab809865cb7daf1bfb7aa6a14b7a012bcb79af88fb782e62db6df82ccb69253c5b65c6ecab5e48fc0b5e3bc3ab5c9d671b5bd70c5b5b41fb6b5b2942bb58f3f59b58b5485b56a3d51b520213fb4f65158b4cd5d47b4a31bb3b44c4952b3b5a46fb39ce1b3b384acb3b36fb290b33c6e46b3396f13b331d331b2f7c59bb29bfdfeb1d91f44b1cd22acb1879600b15ecd05b1029e9ab0ed4599b0daa34bb0c799b2b07eceb3b052c2f0b02e3007b02ab405b004fc03afc2d6ffafc1661cafa95596af92b3a4af2c48e0aef010ceaecb811faebd9649aea465afae9a8207ae995da5ae7da493ae7944e4ae4edf24ae4d1154ae39dfc6ae116160adfd330fadf0cd11add477f3adcfd137adc1309ead86e059ad7d358bad51532ead3472f7ad1c7563acfcc226ace4e54aacb72dd5ac9b07ffac8969ceac84dd24ac5c824cabef1605abcf833eabcbc7acabba642dab8259ccab4fd05fab47c168ab37833bab375f98ab3183e2aaedf7a1aac7573daa8ed7ffaa89a696aa79f802aa743b27aa3faa7aaa1ddccaaa10b2a5a9baaf4ca9b3db89a9959002a9822e85a978a85da96f26c9a96aac6ea958e850a958cf43a954d980a93b0325a8e3b7faa8b43ef9a8912a48a888a5bfa88201a0a862de26a8309f96a809356aa7dcdc38a7cb9e9ba7c992d1a7aa37c7a7493168a7272222a6e28ddaa6cb3a75a6b69f90a69b469ea671ef9aa637651ea62963e7a61e72d3a61c60d3a5ee179ca5465165a53703b0a52b1bb3a5101f33a4f7477fa48e75f0a45dde82a45b814ca43abb3ea3ea9d42a3d65f87a37c86c3a3695407a351c805a351620aa327755da32287b4a30c40d5a2e9ac99a2e11292a2caa6b7a2c7fc9aa26ca445a269a342a21fbc4da21a0ce7a1fe5033a1f057c0a18ba4e2a1806e42a165e01aa121079fa0f59fefa0dc9417a0d17f9ca0a8cd58a08f95faa07fc384a07717e6a073def0a045857ca03370f89fb4443a9fa368a09f8d9bc59f6fe4399f5925df9f4eb1d19f49e18e9f31daa29f0cebc29ea86ab49ea696eb9e8ece269e7e68fc9e7b533a9e6489d39e5ab75b9e0adc7b9dfb39849ddf446b9d91a99e9d6273e19d41e0eb9d379a2e9d2de78f9d2bfdfc9d1cdf5b9cef38639ced4e789cc830319c96f4819c7fd2d69c7bf01e9c71226f9c5293849bbd22119ba978f99ba6d6699ba1d1be9b82695e9b6825899b0fb32f9b0931739ac3393f9ab568a49aabe2759a8040729a51527e9a42a06b99f81bac99f71a5c99c3b6f399b22cf399ae82eb9979852199435be9992cdf2a990af26c98db996298d8c83798cc84db98bde07b98adb7f6988d911f982d74f697fef94297c251f297bf081397a5e014976ee8439760cea2973aa34e9734d0b897289510970ab63a96e35c2b96cd605996c6751396c583bd96a0afeb9672e6c39628b0549623167a961da4df9605cb7a960047c895f21eb595e80b2a95ba52ab95a61b54959237bf9584f92495789b109571c2a6956ac6639562d1839543518f953e51aa949d56769473dcd5946dd55a942865a093f5ea7493e38d4193db6c0993c1c48593b9022c93a597b1939197fd937c2db7936e7d949347e78992f6c94292a559e892974a3d9281fecb9269f91d92377b4d92108e869201500991e5c45d91d38c6f91ce192391cd963b9196a0f79187f0a1917ccb6a9179fa789160ce75915e62a191339f64912daafd9112ddaa90d3209d906c5eda90611eb6902a901d90199f8d9011abe38ff821dd8ff719c38fa2283d8f769d5c8f6e4e748f6398a68f5c0a0d8f16e4c78ef8ce9d8ee5d8d28ecd5ee98ebf37e18e4c49228e00c2418dc665878dc114608db3beca8daaa1388d7b9f048d7723b08d5d3c388d2b62518d0114fa8ce5c6388cd927a78cd2bea18ccace1d8cb1cdc38ca16a668c9dd1828c6ef1678c61ec2b8c46e5bb8c22b0b18bf809378ba1c37f8b893e8e8b6c3c7e8b5c2e618b4466138b0ecd7c8aef99398ae6e8128ad09ad28a7eb7fa8a56cf6c8a2922a98a28f0d88a2738b48a26a09b8a265e998a1929098a14d24e89e872b489da516789a93579899dc35d89753acd8967a3298937799789217b20891b9efc8910e0e68909ecf888f69d2d88df242788c9f55f88af89c98878580288751ecb8819082487f53d0a87ef54ca87db86a387b63f20878cc6ca878463e68783408a8736d78e873585a78730217286bbc4ce86b96834868796f6865a0631864f3db586372ef38505c4478502632f84faca5d84ee4e2a84e142bd84c9c02a84abcf0284aa7e7c842349328411191183fa950d83e083a983d631bf83c596f783a48f7d83966d9083139a9182e9df4c82e9d2b082c38d3082be761d8281217b8257acd98256ca288249787c822a7c968202266881e5b066819426d48175d54a816978ba80e9d38780c237cf809645378052c0a9804cd9e58045d4c7802eb2f480094bfb8008f1a8800813af8005a7517feb312f7fc894437fc3f0297f9525e47f9070317f66683f7f2e4d877f080dc47ed821e47eb6eed77ea93fa87e9c09887e8eba0b7e8083d67e2fcc8d7e10693d7dfdf71c7dfd80037dd381aa7dcfbda37dc347ba7da824d47da774537da273bd7da065d77d717a197d5230557d4162777d3f6bad7d0b235c7cc58ec67ca55d3f7c7e55367c5f86797c4f73f87c1222567bf177977bea31d47be7a3ee7bc90d497b9dd9bf7b92a4407b8952857b58108b7b38ea677b2ff9607b2874187b1e2f817af05b887ab162cf7a8138e67a6bb17c7a39dc967a08fe6079eb21d679cf193a7992c4017991af10797c22f679766bb5795d2f56795afd2c793a433b78ffb37a78b1401b78afe8bd78757fb7786bde2378676868782ab6f4780efbe77800bb1f77f4a51377e9c3fb77e1150d77cad39d77c22bc677b2625b778ad074777f81ca774237cb7727b3fc76f92ad676e4be9976d0a7e676b136b776a36a42767e29ad765b92ea764d077a75d9554775c04bbb75924ed7757a8e79754a4f67752d698d750bddb8744f1b1b74408249743adf317435fa46740e2f5173e1654573d4dfe373c86b1773c7a63473c121d173a47bdf73a28667732192137316138772eecb4c72e2634172d7250172ae4f9b72a3a5f1729bde827296863c728ddfa3722c60c0722598cb71f73dbb71e118bc71c7fae371a826b1718f5f8671843be0717327d2715a36027156f1c6714908ef7143dc0f7122b3db70fe01c270c80e5c70b6d0b370a683217083f0d8706157047041bd3d7028933b7013a31c700a3c416ff3683f6fe8c6086fd342516fc1169f6f6619456f4f8bce6f1def4b6f1662156ee74d426ecd23946ec21e066e9bcafe6e8ab24f6e7c1aa06e6293cf6e5c68646e53500a6e29fda46e17b0e56df990336df021526dc8b7426d954c0e6d8876946d70c6ff6d44bf736d188ab26d118a466ce5de906cd010356ca07c456c8dbc846c79f5976c3111d76c03a3a96beb89076b9933be6b89e72f6b2d55206b0ddf0e6afe9b2f6af5bac66af4af5c6ac137416aa389636a97e89a6a87367c6a794f366a10e08769fa936069f7783769c21a8369ae3f8c697c900c69559b1069355ec469005d9a68693443685c7c53684daf4f6825606667d03d0d6769b47067345d69671ded5267155b9e668b26906672d559666b9b26666a121b6669c944660d9048660cf38765d5c81965a08ffe6590a548656c50c465678ea7654583b864fcff2f64f7964a64e606a564d1b2d964b8d23c649a697e647f053364555661643d21656401d99263f277ae63dda8a263d37a2263ce286763b6d04663b47e46637f4f4a634d646d62c9a13f628e3d73628079fb626bc2946204fa9761b43e77618cc3ee616ea33c612b4a3460a8b6ce60504a82604c41ba604786aa603b4d4a601668065fd2ed665fce25725fa93d975fa55e085f97d7335f8a39dd5f7063635f2088835ef51f895ed1facb5e6d2f4a5e62c33e5e1adb3f5e189c6c5e02fa805dda05f75daca0895d7bd0c35d52948f5d17365b5d1229c05cba67985c9a168d5c217aaf5c0305115bd6ceeb5b9c237c5b89bf035b373e785b365d125b1f16c65aeb7f115accbeac5ab42e475a934b605a907ef65a4653615a16c6b35a0a674f59e77eba5994828e59564008592a6d97592740dd590e1b7c58f0820858d1ef0258b6f2755884944b587b5897585d93d6582802c858274dc35815f97557b65bf357a3a18b57614bff5733e7f157328b3e572a5121571078f356fdb73256f36ea956bca14d5610aab0560a6bef55f6e3ff55b6c5fa55ad7d32559cba0b552178355508c8be54f1181154c8ce28549aeca0548ce3315485865e5483f82e547a9a075467ee585436c57b5430a228541bfacb541a296b54169b2a53f818a453e578f753c2927b539d07545391f1de53858ae85378ea8b5358bd38534825f2531e302b52fd812352d23b7652b32988529d9ca95283889652767a7d5264bd8052290123520f2eb951e0e58251dcfb7d51b62350518b5f04515843c3513cb54950c27d1d50ae8504508e626e508c4964508592705060db86503051fb500c08894fadf4194f8faf384f68afa14f2b64864f0b8cc14ef110754ed22d6c4e72e8404e6eb3404e607fd94e356abd4e28d6354ded29bf4dda2eba4dc098ae4dbec5344db37d8a4da2adbe4d6d642d4d6666ac4d5c91c34d2ef43d4d186f624cc6802c4cb660c84ca80a8f4c49d8a74c2f24934c0654024bfc78d34bf06ba04bd90bfb4bd39af54bb022624b8cc4414b3eceb14b3d62c54b284ee94b2042b34b03993c4b02bab84ad86e7d4acdef404ac76ec14a9b60294a41e4c44a3d3fbb4a3233e24a1f99004a07d0fc49c2b89f49bbe06749b319fc49911a854957996a4953f4e149451928492eb42c490ae91248bafe174892704848740855483bfae04817a75647c79d0947c32eb547b179514798fef447904dcd473c8f37473c5a8c470d340a470704e746f9536746dfead146db2cd946724aae4664b403465cb8d3464a6133463ef025460d1c8645f4edd045cb4ff345b2ce9445b1afcf458a77d24534ff724526c5194524e377451fad1044ee4fa844e6dc4a44805f05447b8a92443df54244040ca343f13eb243eac33543d2296243b22c2c437edcb5436d58e14365ad5c43238c0342cd57bf42b942f942ac76b7427fe286427f24c24250ca62420a679741f315ae419b0ac64144976b412115a6411a1805408c67cd4069c6fb404c1a42401d1d983fee4e9e3fc41f2b3fc2e6343fbeebb03f3e30543f1efdb93f0eef673ebc192d3eb041a53e81e8203e54009c3e3f01393e3c81ca3e1849b33de4717b3dcdacc33dc1c0aa3d75947f3d6cc85e3d6289bf3d39310f3d157af83cba2c313cab61a03c702e743c50555a3c2d184a3c1b67693be40bb73be126573be0aca83bdf86d33bc70ed73bbb2cc73b81da593b6038003b29eb853b1eaa683b00bb813afb41413af86ba63ac076cc3aafa7d83aa1bdde3a9586c03a86778f3a82294e3a54fdda3a281a3839fde9c739fd67b739e3991339dcf2de39926e61396fc9f1394062fc391e3037391c77163901ae7738d7d7ce38d07be638cc779a38c80e6338a9bc60389e599d389646b4386fa6cc38508c7537fad6a737f57a2137e653ee37dee1f937d943ec37d6e64937c73a01378bfe26377ff0373740969736ea0a8c36be322336a8bf9f36a7fadf36a68cf9367d224236563ce0362189c0361bbebe361a069a3613ca14360bf6ef3603c6ec35d39cb335bbcdaf35b847b6358c319a35101dcf3505021a34f1d56f34da706f34a58714345f10e5345d66313448ac4f34188db633fd5f4b33ec80ef33ec379d33d20efc33ac3244334f202d333d0b93333b44d33337f93d332c43493328538d330f0a9832cc4f7f32abca5132a50b8e32a4ff8832420b9b3222f19f321f9e32320d005f31cec5cf31b381d3319e1d0231999ce0313ff834312a635b30e11c1030aaf471307dc294302c0e1d301617182ffcf94a2fd887942fd7ca0e2f975d632f9602f62f783fd72f7758ed2f32c4392f0da8e62ec9ad372eb1516d2ea190992e4747b12dfb8a982dca0dde2db6284d2da3688c2d90b7552d76f7542d4387742d3d3dad2d3bec102d3a26822d09a85e2c38a2ad2c0a5b642c09e2e22be01cb42b8d3cd42b6c45882b69f3ff2b4cbbd72b24fb0d2b103f682b0b3e2b2b09e8cf2afc2d892ae161532ab9d8092a923c142a75401f2a407c0c2a32296529e24a2429cb657329c76b6d29c1f06d29a8fe0b29a7553d2994e1ec297d76672961e7be293abc8b2936bbab292535be291b2ce828e5e91528ddecf528c981ae28c5f4b428bcc4aa28ad096428985f7b285fe03e2836be1927ef374927b0027e274ade7127420eb3272224c7271c953a271b41fe26dd8aa526b0884326a6231426841b8d267d3aaf265c8f5d26544390265076be265048b825dff12b25c4b4a125aecef825a77c512594b13b2575b1f725616b88254ed2352541d83a253aef6225225ba5252213392517859a24f8d62024d5edde248c3dc024785c4e246c447824631075245dbd5c244295bc23c8d08223b1a51e2381af942381a072237ebaee237d9e5a2363c170234e163123482bb7231125a4230dcbd222df39b822d9b73822abb2f4228d153e2288846b2277db05227449d7225bd2c522411c6c2209b2622202bd8b21e0201721da9e4d21cc232d21b3de03215905392154c3402143cf3920e3d17a20c5b25b20bdeb9e20b89a772094f8de20782c7e207071a82044e8342029d5da1ff9e0441fd4332b1fa953da1fa384bb1fa060861f817e811f6c03bf1f337c431ec0d83f1e8ec9a01e7fb6c91e2f17031e20bdbf1e0f7b2a1de5cca51dde6e291dd013a01dba6a311d7978631d5b57b11d45c3d11d38cac41d1467ef1cf587601cf44dd21cf0cfa81cd1d77e1cc353f51cb954d51cb1cf841ca80beb1ca259421c9c408b1c83864d1c747d461c60e3ae1c3e98091c34c2ce1c343b1f1c224f101c1c91f51c044b4a1bee23441be5f0f71b65e2fa1b087a841ae6063b1ac9d1a61abff17a1a971dfc1a7c6df51a70b8671a6d66741a6413d31a61ddfc1a4dc92f1a3f37c11a3cece51a1b7f441a0550e119fb288219f142cc19ed8a1219ca081a19a78d86199954fe19735e22194c096f1913e5bd18b3cfa7189faf6b1885786a18808a6a18503b56183ffd291839253c182df83d181ee90c17f2f6aa17f2507417c1464117be43d1179b1ebf17621d97175afe29172656b8171de0341717e4cd16ead67916c3293a1697ea58166c1d1c16455a831641cffa161ba83215d7137515ce05b815cd62a415a17ef915a10d721599a4361577312a154f0eb214dd367d14c12e3d145c022914250a14139a384313945a3913895144137fe33f137a6988136e4c59135c371c1357f983135604bb1324dac112f6918a124efec5123d32801211e4b811cfa7fb11cc79c2119cd0321174a26e1163ce6c112c41f6111f9ba410ddcc8610dd167e10dbe4b810c9ee74109e0e83108d37641076af7b1059dbf81056c03c10389d6510180fed1017b8b01004b78610034f9f0ff819580fd8a24d0fc4c2660fb80faf0fb629940fafdb9d0f6a549c0f26e3420ee0895b0ed8bdd70eab79a90e632ef20e5283760e0cbbad0ddafcb50dc789a50dc016900db2c0230d97cec50d91e61c0d8aac0e0d4614880d45d9fd0d112bfd0cfae33a0ce8712b0cc69f510cbe7c520cb9835a0c9f9ce40c9be0e80c78fdd90c6544130c2dd7ec0c18c68c0bdfc9090b48e99c0b39ef080b2adfd70b120d360ae7ed6f0ad8b8950acabfb90ac6b0980aa97a1e0aa90a1b0a7c577f0a7c051b0a367e0409ff051d09dd593209d0aa1f09c8b7b309b0118709a791260974ef07095afe40095a51090949463808e66e4a08ce1fd108b179fd0884cde6086fe2fa08669cd008325f5b0826028e07e12a1307dd201507bb964007abe98f0791bfa2077dbb5307794af40746a13206ff8e7a06fd8f7c06be42e306355918061f41520617a96a05fcb80c05e6516305e4e7cd05dd49df05d8ef2505c5572f05a3012a05960b0d05587b1c0517f2aa04fe812904e34fee048e4584048d0597043b62260422e53a040a36ca03ead1d403ceef0103cd90ae037d38f2032fd6da0313ad4c0308c1b6030346d902f3b95c02cac86802c2cc99028dd5f902529064024711e5020c7a6d01673551015b9848013ee923012f640a00fb96a400fa242600e687ae00c8ec8c0098c01400863f0600684d160045af57003f1fbf003476910013d885
  | 7 => 0xffda5717ff54dc0dfe9ff2dbfe827461fe1e8d22fe1e1d1ffdf1181ffdab9108fd741821fd45bd23fd3dcab7fd25248bfcea020bfc268d01fbdbafd4fb6ae9c2fb688518fb5253e4fb20fc93fb06d2a6faf2ce57fabbb436faa0962afa72a280fa4a40fcfa33dc3afa3355e7f9cd3446f9aa6c1cf98cbc6ef9816079f971cb10f9525ce3f93a6a33f90b1e11f8cd8e20f86cb08bf85862f2f802189bf7d55e5df7b0752af77f49cef75fe4d8f7316ac1f72fb29df721a2f2f6f24bf6f6a4e9def688c050f67dd4baf63fdb6cf5d86ea1f5818d71f4bec830f4b3fc27f4a4770ef4888c92f46f372af45ea6e9f43dff90f3dd601af3b432c3f357b79ef33215aef31d8197f2cef6e6f2afa9cbf2703cc4f2687594f24c0a47f1f7876af1f6c813f1f6804af146460af141e96cf12bc31bf112db00f0f1eef5f0bd4c39f0bcd2d1f0ad0966f087d9c6f059bf6aef711b71ef55c548ef05842deedd4324ee787046ee610b92ed4e4eb0ec368581ec2e6116eb7801d3eb6459bdeb60bd54eb490181eb3a6dadeae9b199eaa4c5a6eaa26365ea96b5fbea8d645dea876b1cea4a41bdea4821f6e9f5cb54e9e5301be9ce807ae9b48346e9651e1be93239c4e92d16bbe8608a74e839bbffe8399f47e830ee01e829d5dce8002116e7eabb86e7691b97e767917de75b75cbe705250ee6cccaa7e5aaf9cae58619b0e4a0d624e4934a5de4930f0fe46f939be4221c6fe419950de3cdca90e390db2de32e7c85e30df9bde2e1cf30e2a0e18ae29d0c4ce206d307e13957c7e0fb6459e0e9df2ee0ac7855e0a1332edfff99a3dfb2a9d8df91d838df8dd596df5ec0c3df36cdc2de514d83de1fa0f8de067babddbbaf23dd79ac3edd17efc6dd0e84a4dd053005dc43641bdc1ae5dedbd59d7ddbb84f51db392106db0eda99daf9de6cdae93e6edac9ec04da90d070da7206e1da689c6bda628c92d9f85b6cd9f5b1d6d996366dd9657a27d9546c15d90acf72d90a35c4d8daf8f1d8ab894cd8a19d04d8889534d8548519d8085d66d7e8bf0ed7cc4db7d7967b68d781c91fd7699162d6b6b975d6aca5ead6ab937bd690a7a3d65ca0b1d64f0d8ed5df0228d571ae2cd56ba7d6d4cdba98d4c9dc3ed4c8241ad4ba146fd47faa65d45ef237d40e1a96d3f2f7b0d3bc4cf5d3189555d2dca0d4d2a799cad2a4ec7dd28356e3d2748e04d213ab3bd1f3b092d1cf282fd1a2e367d17b8eb4d1460779d0fb8ba8d0f75ca7d0f0291bd08c321bcf8f3990cf77822dcec43498cea8243dce81e1a4ce457ae3cdf03b78cdda2a44cdae887ccdade5e0cd31db19cd14e295cd0b4976cca2076ccc8cc9e3cc683ba5cc1396fdcbfd9972cbba8ccbcb968a47cb935e34cb394150caf5420fcadb8c8dca515609ca2bcc7eca21b8f3c99eb45ec96ae733c9190fd2c8a21b1fc8053ab0c7e9b2b9c7a1c4a2c6cd8d34c6881e31c5f8fbf1c5c95f7ec517f670c508ea6cc4ef467ec4cd0f44c4742c25c460b70ac418f2dcc3ddd9f0c2fe06edc2e3ff34c2dc3101c2bef880c286a23ac2842310c230f7c2c22bbbdac21142a7c1ecb871c12848cbc0c30fcfc0abb023c07a40adc0207b61c001dcecbf72ac7bbf4f9a42bf34a77ebf33c927bf317b0cbeb4071fbe8250abbe3060f7bdeb56fabdeb0621bd464f13bc1406aabbcd82b6bbb3ea04bb9eed28bb881c99bb56042ebb426926bac91297ba1b4c91ba18cb5fb9cefa15b9a7ddeeb96e0efab9327198b911a4a9b904f2bcb8d379b9b8b42296b89695f4b88ab5cfb80635fbb7d24fbdb7bf5d72b75a315eb72ea7eab6d96cc4b65a877cb5ecb329b5e19096b5c3b8afb5972091b57cef23b56a3d51b5377757b520213fb4f7d286b44f2af2b445c825b4451767b42e92f9b422c168b41001a7b38c11beb28ae8d4b26a892fb221212fb2005129b1de495db18db488b18a822cb17cd883b1768fcfb13f363fb13788e5b1355057b0c55a85b0b79dd1b0b3c7d0b00867a8afe6240eaf87c603af6a8a5daf3b54e4af1cd924ae9a8207ae8160dbae56d531ae4d1154ae3e25a0adff204aade43bdfadae1d48ad440d1ead3e2658ace9d3caac824c7aac7a05c5ac23e79eabf3cb28ab7e9965ab54e837aa253b60a9b3db89a9960aefa995a3b8a958cf43a900678ea8b24155a8953448a809356aa7c15c5ba7aa37c7a711f4bca6ae821ca6917a1ba6836a70a64f0e70a454ce78a3a34310a3916d6ea37a0f0ca3367925a31e689fa30c40d5a2b97f1ca2a15be9a232a952a21978b8a20e70aea1ee57eda1c2245da1724618a165e01aa1498afca121079fa0f24894a0a98600a08d8a99a045857ca03cbfdca00ed0e49fb4443a9f64290e9eac96449eac72a19ea696eb9e630aaa9de94e309db31b949d92efd39d85c5ae9cedbb669cdfbf779ccdfb599c58cb039bfdb8c89bd7f12f9b7e48739b40b1a49b3ea5da9aabe2759a57a0e39a42a06b99e702a3999e76f0999173dc98618414982d74f697d0945597c251f297afce4797676b9296f199cc96de671096c67513969d6439968153de963d0fa395656ac9946ab2f894638e2a941de06193f511db93cbaaaa93ba988593b9022c9329574392b892bc9281fecb9201500991d99cdc917fef8491704c8d9106bca790acad3790a1110590626181904ba6ac903d433a90199f8d8ff4e5df8ff103278fe635788fc7a68d8f1e8c028f16e4c78e4c49228e20f57e8dc665878dc114608db7b3748d6843298d38c9fc8cf248bd8cb86ef28c50ac6b8c4ddb408c4197e48be582d18b3764fb8b1af31d8ae6e8128aa9e3c18a7fc9438a586f3489da5167899dc35d89755ad1891b2e5d88f7fdeb88f69d2d88e6d5af88d7e48c87e8efde879d78a9876afd7d8758a04a8736d78e872e153586e3909d866bdc4b864ab2d2861880f385df0c2685a1a6e7857663128542a94484fd03aa84faca5d84ef0d8184d375aa84a8b26d83e171e383d631bf8386beec82c425d48278e844825aebdb81e5b06681c15c2b8175d54a81362769811fb4418104aae580ec36b980a4b2528047d1aa7fe404707ed821e47eb9791c7e5bfb1b7e45addb7dddf6f97d9c4bbd7d9b71a27d8e3c127d89e5577d4f64707d4cb5b77d3bf1c27cdcb6327c968e297c7f00017c6bb0367c249cd27bee91617bea31d47b8e1b2d7b6a50137b6467d37b5f60f07b58108b7b5099ac7af976ef7af853937aa5347b79cf193a79c450be79ac41fc78777638786fdd66784ea00f784453f27820e20b77db11e877985c3b77862c1a775596b27719a286770b809975f6348475773971755ac36f744f1b1b737d26b8737aba5a733903327305833a72eecb4c72a36090724d34ed72111c9171c973d871730a25715173a97143dc0f711c875c70fbb85270803665702e14906ff3683f6fd342516f99c1866f87355f6f4f8bce6f3e20526f12ecc86f07b7496ecd23946eadfd706e2675d86df64bef6de0c4856daeef9f6d1fa11f6cd010356c03a3a96be4ba9f6b89e72f6b840ef06b5985dd6b2775646affe37d6af494d36a6e3ddf6a59d1a26a2ada156a187d4b69c21a836930c193687f598f6866ba3a67c42e2467b595526772c2e46756784e673d7e2067179970670d8e7f668f0eaa668b26906657764a664c380a662362a4660cf387660b9945659aabd4656c50c4651d39ba6504728f64be1bf864b8ef186497c6e46481e8bd647314cb643d2165641b962a63f903e163dda8a263b6d046639da644637f4f4a6348555a633629a862c49ed762933bda61ffc558619f10ad618cc3ee613dca4b60e5da0860869d4f604786aa60158f4e6002cf8d5fef08a05f7e21e35f78b6b25f7063635efefa385e6acdcf5e0cfba35e02fa805daed8d25daca0895d85f3905d6fa6695d2352955c7093615bc2c2585b9a736f5a8a6ea7594adb225915a30758f0820858dca1b0580f7c87576afce85752bbab57488d2b56fdb732563eb44855f5b34755f58d0455e0d59d54f1181154a05d3d53c154c353b060535348006f52ff4ce652e5766c529d9ca952959b8c52767a7d526e085351e78c9851780d89514f1900508c496450873cc94fa74cfa4f968db84f160bb84f1136854efed20c4edc4d8c4eab701b4e9429cf4e72e8404e41d1b54e2941504e0591ff4d7f7a584d6bb3ce4d5c91c34d1ee1654d0995974ce7fd4b4ccb53114c9c53e64c6595114c2c057e4b3eceb14aa8fafa4a9f642a4a31b4564a1f99004a0da9f349effc8d49a467e9499c15264985bdb9492258ac4911cd14490ae91247dd0161478f3c7447241970470704e746edfd9446bd38fb469343344612afb245d9d089458441c2452b36594526c51944cd56cc443790264403757743a5650443811b92436d58e14337e379431ac9aa419de93e41761a1f4163178741623cc8408d826b403b9335401d1d983fbeebb03f7b670b3f718bdc3eb3e1ba3eb275ce3e9555bc3e3c81ca3e1933a43db6f7cd3db252c43dae10a03d94ac093d22dbde3d08d4e03cccac733cba2c313ca3c7353c7ffc1b3c3011203c2d184a3be91b5e3b9b6bfd3b0560d63a8247133a6e66703a48af9039822f8f394062fc393c18e53927e19d38d7d7ce38c80e63389e599d389bd8223899f680385864ab383bb12837e653ee37b3b2b337b3084b3791f9d436dac065362189c0356828b735101dcf34b9aa74349628af345c91db33deda0433c12d4b33ac3244333b44d33339323432a50b8e3284027032312c363211645a31b4144231999ce0314777e43136d3b330ebeef230e1db673041db7330360e26302c0e1d2ffcf94a2fe5417d2fd7ca0e2f55bfb12f3c21e02e75ce8a2e70544a2e39e9622e3589d52dfb8a982db6284d2da3688c2d727ac02d58ac1c2c918a1f2c76c1802c418aa32c3d216c2c0b59bd2be4b9d52b103f682b01112f2ab9d8092a33452c29f2354b298f19a3298109f82978d9f5291d2d9e290144a328d7402e2866e87827b80a7d276193f827614aa6274ade71274722052721454d26c4333626b21e9c26b057dc26a35a8f26841da1267d3aaf2620dd5a261a1e9725b71ea4259804a82594b13b252894dc250eafe924b50b3d23b0e299238b2a21230c706c22ec6bf622bf369622a7d7422282bbef225c837e223ec04021bc5aba212b3b5621187b952105ca5e20b250b620af398b20a5a38d1f3509cf1f024fdd1ee158911eb1534c1e8552711e7efbd81e56745c1e2eeb121dd013a01d40787c1d3c7e761d1c68461d09f4f51cf289701cd6fac71cb1cf841c903ff11c3b07bd1c34c2ce1c221c6d1c0d72841babd1221b656b271b644a521aebaead1abff17a1ab721bc1a3cece519f92e9619f24db819c9569919c589c718d67e9118c3e53e18b6eb43186de929183ffd2917b7a8c5173de38b1726b827172656b816f2b16316c3293a1682dedb16607fe016544cc1164eca41163da3c91620c5fd1602284715b62f751599a436157ec56b155533201528f10c14c9d64914b8e242142dad80137a698813494634133f70201324dac11315738f12f6918a1203dca911d8a9f9115adfae11538132114526a91144a3c110d3b65010bad6da10adddcd10897af8106960db1065e2b1103d7d0b1026e28d101d1ef410176c4b0fa9d5d70fa94e280f91a4fe0f63364d0f5b04000f320e5d0ed22ae10e7d8d8d0e3ee4af0de5cb700dd926dc0db44aca0db1ffee0d703b8b0d64c1fe0d1ca08f0d0e68070ce8712b0c88f8c60c14c2740bf59d730bb510320b96bdbb0b67637d0b4e99ca0b3bda090a9b69c10a8cf7d60a5fe98209d0aa1f09ba6d8c09b6e303091692020916207b08c421bb08a8b0e508935125088246d108524986070f4b4c07096d4206fe644d06ef7c9106e35f6206d14a250699edca0635591805b2458905960b0d0586f7c10544bb0405418ccb0511e33b04e34fee04c0f9ef0452df8f043f017d0415ac2c0413218c04024a6d03ceef01037fd3fb0379ca8f0324eea60308c1b602df67a501ff642701d841fb0181ceb6013c9cae01352999
  | 8 => 0xfd45bd23f67dd4baf1f7876aeaa4c5a6ea96b5fbe8608a74e6cccaa7e4a0d624e4221c6fdbd59d7dd8085d66d45ef237d17b8eb4cd0b4976ca2bcc7ec5f8fbf1c517f670c001dcecb96e0efaad440d1eac7a05c5a1c2245d9b7e487397c251f2968153de93ba9885932957438e20f57e8db7b3748b3764fb8576631281c15c2b813627697e5bfb1b7c6bb036786fdd66755ac36f724d34ed71c973d86ecd239467c42e2464b8ef186348555a5f78b6b25efefa385752bbab51780d894612afb23d94ac093c7ffc1b389bd8223211645a2c3d216c2721454d26b057dc261a1e97250eafe9212b3b5621187b951e8552711abff17a19f24db81026e28d0fa9d5d70db1ffee0bb510320a9b69c106ef7c910699edca
  | 9 => 0xdbd59d7d
  | _ => 0
def PT_I : ℕ → ℕ
  | 3 => 0xc830200004c33200005234100000233200007730200000731300002023100002962100001f34300008834200001330100004a30200003b31300002830300001b34200005e34200003c32100004934200002434100003234200002a323000005303000011312000001343
  | 4 => 0x15931000007424300034435000015020300003b35000018e3020002ae3130003bb2140002d3b300002ce3040000af2140000113500001ad35000024c23200003b32100018f34200018e33400000f3040003493500001873430001c42400001f63520000ca74200023023200009f31300009f3510001a933100037825100005e24300004b33200006a2140003602230003572400002d373000030334100001d30100009d2310001a93410003452400000303200000243040000ea3500000f03400000ad34200008933200004331300031c24100036232100025935100013e34300015230400005a3510000d43420000bb32100015620400000f3210001c535000008a2200000ee3520002cb23200009c34200009a3530001a52010001b73230000ca6100002ba2240002d83530000893420000e631200000f3510000d12320002db30200002f24100004732000009f3410002b232300027d25100017e22500007224300029732400002932100015b2140002572520000293400001252050002472420000ed21500023a2510002593530001d634100000c3410000783040002483530000783500001e93320000d7a2300000432000002c23000035d3410000a021500002e3130002173240001fb3040000f93020000813510001ed3050002093340001dd23100006c3410001da2510002063030000aa2050002d62050003c73120001613420001763420001d73530001ad3030001cc35200002a30400003d2410000e63520001892420001723310001aa35300007822400001620500019435200011834300002325000018a35300009c3130000f03030001723530001922010000f035000013525100011f3420000172040000cf34300014935300006f34100013f3530000543040001182410001172410000583430003493030000f924500011635300003a31300010c3530000e725200001f34100002d3030001063240000fb3230001723210000c823400006833200000a3420000bc2240000d935400009a3130000b02240000da3020000ca3420001a93510000942200000a93530000443010000f032100009735300005931200006625100008a35300008935300005c25100019f23200005223400006c35300006535300004523400002433000005935300016631300003125000002435000002722400001e21300004432400000a2430000082400000052500000022340002f03240003883240000063530001e63320003552300000243210002a520400008935200008b3230002cd2500000e630200011f3020003ed250
  | 5 => 0xc23620000e231500062622100024f7130004e93600003e72200005e72060002573410000352040004a221400053564100035374300042621600068e3500000d83050006342050006b6b210003457430000a23610003642510002d431300022eb530005c62400001ea2060006002300001b43130000377340001e42060002993310005c23240007093040004e525000074820400009e33100016b30100016b3610001ad3410004552050001d22030005ec36000031f3210003993600002b720600022ea1300054d20500043f21400007b24200073b36300035121300023c2210003642160005cb35100004c321000037b210003513130001a43040003cd3240002fc7430004cb3040001392310004f27200004f836000005225000050936100018f3040004dd2310002963010002e874300045035300039336000026a3040002e371300064d2510002ee3400001593610005cb331000511b4000005b22100002231400031b3520002f52140002ca2430005693600006ed3640000d53320006ea32300039e3600002a52030003232060000022010006e13340004f2b300005623500004e930400031f3600000ed2040001392300002a52500001e422100010863400013f2160000843610007bf2060006c936000022224200026a3120003ff2210003773620006c43640002963230000042510001537530001303040000ea3230005707400002893420006b43140002e8a04000306230000068a4000020e3130006f63050000e23610001872320004931030000cb6410006a93610002d62010001eb31400065d2600005223500005ea3300001c23420006a236300039d2050003c92210000cf3030002777130006cb3400003d1a1200074b20200026c2410001913610000cf3500004e831300047731300025735100025532300036c62500024670100010f2240000fa23200019436000020022300031b32400024f7430002b67140005a53120005e86140003f03120002452030002e43140005623400001913520004233500004aa3400002fca0400044923000062f23000020130500014c33100063421500062b2400004d6305000445351000246a3200059434100051174000013533200003432100021e10200000422000001a34000041e35000006d20300060c2120005053040004f031500074f3040000377140004dd3310005f52410000cba320004f27300000f424100063ba5000002c2130005ad2310002f233200015931400054f331000022301000493f300000ca23000049310400068d6200002a12250005ce2300000102430000202410007f830300002e20500060c36400015834100000f2050000cf32100017235000024f7230005b22400005283130000c23420004383310005f1361000493f400000c93140005ae2510005e93140005e436400000b31400008935200050733000002a2030002db3320000ec34100022a361000493e140000c620400020e3610001f37320001a674300005222100002c2030005992400002b72050000ba20200036c10200025e3120000943130005b03600003bc3040004bb2030005822500005b93620000c33320005b43630005b33640004ab35000047920400022e63200025a2030002e872300036c72500021733200056c30600050d3600005a43640003df3420005a231400022530300055b22300056a3400007dd20500036c62300021a36100000421000022931200014c34100055836000058b3340003c73420007432040001ee332000522304000230204000261a410002a52600000cbb520005352410005773630002e43630005753630005733620002a1243000493e4000012c7430001342510003f1360000086b1300000b3010005dd2040003c43500004613120003b3a140000392140003a33500000cbb420003993030001b73020000fe3510003c436000022ea530007f13400000f135200005e3600002d9304000018340000388a430005333640001923320000382040004935000002f52350002867310003083600004e22300000b12140004e122100011b35000007a30200053f303000493f1200024231300024031400036da340004df2260000c235200037336200032122100040e34000013135000036c6200000f023200002231500021ea420002e36210004c02140003a936000023f32500051d303000136360000493f100001473030004f33640000cb232000345a2400039d20600024c3600000a374300021e6250001c23140001473130004e13340001313400000573210000893620000673010004d93640002a62030004d536500023a2230004d33640004ce3630000867320004cc3610004c736200068da040003db21600047a2410004c036300011a3320001bf2140007d83600000757320001962410000cf34000063ba0100051030300006a7310001bf21500018e3610004cb3210000e520300004031200011036100022ea4300045c2630000882410000b53620001673410000043210004a136400027a2040000003040000567320004382310000772320005813500002466240003dc341000075a0500039934000010933200022863100051035000003e33100006622100043a23400030035100047034000006433000018b3050000d43320001c32320000c93240002ef2500004302640000522410001f474100031d2320001a823200042a2530003957130003003610002e3a5100046a3340004282060004673630002e93510002342130005a132100046336300023a2150000843410002433010004192510001123610004432040004142610006e92400000f02140000077430000ec2040002f82140000392130003fa23100017b2060002de7030000cb632000075b1400042e3140000cb2310001593130000643600003e02410003db2620001c93230001fa2040000093400000b532500015f2060001b731200041a3640003b92310004183240002c53150005693210002503410004143340003c022300035e33200008431300013136000078436000036c72000010435100020e31500033b7200003b42620003ff364000277a510003fc3630003fb36100041a3210003fa3640003a82130003f63340002543600003f536300004b31400002a2120003a82520001d73120003e83640000843510003de36100068d7130007432060001c43010003d533500021e7230003d233400024fa540003ef3410001593510002553410003ca3630001a82150001bd312000686360000153a120003c633500001b3320004693600005c03600000032300003be3630007f83600004782500003b23620003b03610000522400000582040002373040000d02060001852050004073120003a136300003c31300035025200048d21500039836200068e303000075a0300036330300041730600021e725000191301000090350000110332000747b05000108a120000ba2030000e321300034422400047920600072622000007f30300000431000033f23400034421400026e7030002083510005dd26000010436100074774300032f23000036636400032b2530001f4a530001f3a530000d43610005e030400035e3640006d123200037730300035936200035836400031c2520003543340000803010000cc30200036420100004b3600001f460500013d32300021e72000023e3410002fa3200003423250000cf3600003072530003413640000cb63100050034000012331200033c3630001e420300033436200009510100032f3620001b73520001a6a240003db21000010e31200032736400047224000052631300010a3010002f22520000f02150000403100002403610001b736200070936000004b3040000fa3120004e930300003d36000030e3650001ed2130002083410000122400003b23210005ef2040002467410003053620003043640006dc2210002ca2510000313050001f03210002c825000000b3150002c02430000e23140000bc3010001603130002ae2510001d33210000272210002e53630002df365000037a040000b532400020232300016b3510002d73350001c522100028f25100028b2530004f26310000842030001eb3510002cc36400012ca540005a13620006302320002c633400027c2630002b53630003a33600006ec2050002af361000117351000108a340001c934200026225100006a7250002a43620005e720200025a2130000603010004402030001093410001bc3320003b37100007f72500000f131400025524500039d2020001173610001123520002a730300028f32400028a36100028936300005e340000007a140000372040000453010002843620002ad20100003820500003b3230000377150001ee36100063f7130007432050002703340005c13050002913040002683630001eb33200022725200026636300078536000028670100009233100033a3610002563630002533620000153120003a334000052b33000024e3630000a3a2400024d36300020423200052636000007234100031d21500014121400020925100020825200020726000029433100023b3630002363240001583420001fa2530000d93600001f526100049633000006b221000191342000086a4300022c3640000a13010001682320001ea2140000cbb020001d022100013c33200001836000021020100002121000022036100036633000016e30100006aa430004282040001ce31200063834200011131300021b3640000303300000713400003402410001c626400015a312000056a430002013600001bc2300001bb24000015130100018e3410001b92520002073450006402200001b22530000183500001ab2420001f836200004d3420003c33610000fd3510001f03250001412010000d535100012d3010001e13620001932620001d936400001fb030001d33240000376040001cf36200001fa5300051230200018e23500010f31200018325300003520300017d2150000093600002013040001bc3640001bb3630003043210001ba36400020c3040002c930400016b3410003dd2300005ae3210000fa3130001af36400017d2250001d03020005e030500016f2510001762240001752340003553600005103600000fe3320004282050004ff36000019d36400000935000032e30400001934000001fb4100001e2050001502520001a93020003af31300018e36400005a30100005930100013b2530000d830400011320300018232300018132500017f364000493e100000fe30100012a24000017b33400013222300011824100040922100012d24500017536100016f36400011725400019e31300010f32400040a20100016133500076c3600002e3b0100076e2100002a93210002ba3050003b375000017133000010d21500056935000015436400010823400045a3210007d53600000fe23400014936300007c3120000f325300013e36400013c3640000e32530000f221400008934300040733000015330200012b364000246b0200052236000012136300011e32400002f3140007853400000223610001163650001143640000be2530000bd2510003c333100010d33400005733000010b3640001d220600010536400030c2310000893020000b121500000b3610005e03600000fc3520000a62520000f23630000ed36300021c2030000ec3630000e93620000e63650005a132000056e2240000df3630002b720400000a32000054b32100006e3020007eb2060000d73620000942520000d03340000cf36200052e2300000ca3610000f13030000c43610000892450001c52060000bf3630005693300005dd2500000083010003d33410000392610003ec3150000af3640000ae3340002b83120000ad364000039251000065250000022332000153b020000c230300065e33000003235000009b36300002f3040001f46030007093500001f470200004b2150000ba21200008f3630005813400002972060000873610004ca33100004323500008531400003761300008331500008236400003521300007b36300007832300007736400007636100007336400007136300006b20300071b30400009033100002f21500002e24300006c36300037136000005230200006536400015370200002026000006236300006132400002422400005d3630000142530000102600000513640002623600004792050001f4b1300006e33100004d36300000f21500009c2010004ef2050005ef2600000042210000433140003743030005813600005ba35200003a3630000473200000363640000343640007f83500002373120000a432000006e221000025324000024363000153b5300018f3320002ce34000001c36300001b3350000133640007f83400000123630000313210005693400000f13020002fa31200046133000000e3640000553010000063150000053320000033640000013610003d175400003622100024663400001f7240001353620005e871500058f3600003663600004b16320005c922400002f24300005600000067e350000493e3000027fb130005dd2030000c230200034a35000028675300025a20600039723200005e3500004973610002a3323000439360000659a5400003700000022eb1300035362500030835000036c62400045d20300077e2400004eba040002867510004393040004d636000057073000001f00000011733200050a2260003807420006b6b4100010b2210003797130005103400002002010000fe361000007000000180360
  | 6 => 0x16a210001c4753000063b0100010162400006e7150000166040002c9715000029b5000029c3700001c37420002306210002b063200026061600016a72500008eb500001b42300001c174200019ca4100018b7400003183400000fc7610000e7b410003b3b31000220e3000011cb030000e9b510003f9350000057b630000c66140000877350003b3a0100012023100030270400011d76300012432000012c71300018570400011c7620001e6340000225b3100012b3120000302150001f337000027e370000309a5400007d71400003637000008761600033320100011672400008eb600000ea31300008eb040001623500000b7e040002c8204000220e5300020b2040001e024000005337000024da040000b71020000ed3420001f33040002413700000d0b510000b74050000af10500028c73000000660300005c33100005230400005e32100013d22000027da410001fa1010000af5010000d0b3100024c615000011724000384b01000199754000138a140000cb37000024fb51000196741000087a01000087714000084b21000335b410003483600001c1741000029a40000394212000264a600001017630001c53610001d271400012123100018032100041b2400000533600000b7e4100002a3010000b93710000b7f020002a2732000240b410001f33500000e210100005971500017c22100020137000004230500028c720000163a010000cfb0300014071400024c6160000f27630002c820600001c321000256b6000013732100029371600002932100026f6410001017600000f07630001756140002663320003417300000fd50100013871300017f7130001d122100003c3050000fd1020002e710000039c23000006e61600001f36000018c25000018bb030001423120000f2b5200000ab630001faf310002d722000008e7030000b530300023824100003572400032734200013c2120002622210003a0314000211a410000db72000010331200000c37100024f10100014b2320000e020500017fb0100038a20500001c3400000c8304000237713000384b510002b634000023c60600029772100012422000012c71500009322100016f74300007e3430000a93050001c31010000b034000027672500007a2210002b061600020520500012f3520001b12210002cc3600000063100000b7e510001a63700001113700001c720700016a7430002f13400003892210000cfb6100030e23000008e6240000e7b510001992010002b0a520000eab140002617300001faf0100013b24300027c205000386373000072b510001f620400038337400022573100039c2500001102030002c96130000cfb6300016173200015f21200024f6340002b0614000011735000260b5200018c2060001c5315000225a310000591010001302210002c9713000084a610002407410000302710000c66150002b930500015c7530000877150000ea71300026072600012023000022a3210002116160002cc34000025236000042d2500000b7e4500024d6600004223040004313400000aa72400005e37000040f2700001923300000e634000025e36000013f3120002c9a6100007b71400012723100036437300014c742000203350000163614000297a510000b7e010000e97130000d0a3100030125000015034000024f7360000813700000b7404000261b4000035d374000072b010004202700000b710300007e2120003923700003441000002b01010000cfa030002163300000166050000af10200016b3510001572130000186050002143120001392320000c4a5100023cb5100039f3500001cf70500003b3210003c7250000264b200001aa3700001ed2130002823400000c4b5100004237000012d2030000002010003d2a5000018b7600002863500002a2b320002a120400023c7160001c83400001c361600008710100023761600012d26000022010500005637000034737400005961400005762400014b3500000117140001043400003433140001fb3310000eb2310002e760300012c74300007523000033d37500009f30100033731200005132400035d350000240b51000276a430001de2120000e761300019c7600001b433000007d76300026fa4100012674200008e7130000ff212000087a3200028c7400001fa641000119321000035b610001f13210003d2b230001dfa1400014ca0400031d3300002cf3400000de30300004236000022010300003564000035b35000016a62600008eb210001bb3700001e41010002ca3400000bd3410003d334000006c7630000b750000023c6040001a92040000ba3120000166010000e9a410003293740001142300000a0360000084a51000260a5400013e3320000e9b410001f923100010631200002d31200014010100005a321000220e5400008e360000199a15000256a2400005776300025e3700000dc2430000f2a620001851000000d0b21000220e520000d621200031a31400016b31400012c1010001347030000b7e430002c96140000dc2120000ff20300014731300024ca520002863400002352700002003120000a03510001e736000022d35000015ca050001fb3230001fe2200001d21010000732210000fd73200031137400024f3510002ff1000002413060000f7732000225b61000101a2100029f3410002c6b40000237a51000144a400000b7e230002813510002617400000752700002205020000f27210000357630000b7f0400024f3610004043500003083730001e63600000cfa41000087a140000b75030001407130002c23040001bb3120001dfb0300028b3420003013730000ea7430000166030002c9b6100002d214000035a2100011b33100000d10200004b24000002022100005cb5100006e61400001161200007bb320001852060001222020000e27540002cd26100008e304000211a5100013861300016b33200010b221000154321000225a53000302b5000008130500011b37000027b6130001636010000db7430002567500000533400001d2b520000d875300023c6210000523700002913300002ed371000220f300001d810100016a62400031b2700000f6301000240751000072332000220104000029b2100012a2150000703410002333050003d33700002533700000f9212000011b010001d27260000c41010000cf732000201321000029a500000f835000036b33200041320400001610000000a7630002f4350000341b3000002235100007f3300001c3b530000413120000e77130002116130003fe2060002d937200005c10100019e2210000c67430002af2400002d637300032a350000006704000211a5200008032100026b3130003bc3700001e4615000072b410002af2510001dfb050001123020001552120003af2040001fb340000220f400000343030001756120000b7e130000ab2210000e76120003242050001faa4100008771600016b37100017b2120003903400000fa3610001b932300000c351000018606000072a0100017230400008e10000010022100027b6140000223410001b63120002c03750000af7320001e83130000fa33200006934100012c716000029b200000de3600000d17310002bc3710000aa7530002bb373000211a010002cc3210001642070002a32300002ba37400005230500022050500010a3300000143020002ad3700002a12260000e027000038c2040001bb3040000ea35100033237000023520300000c3410002952400002f23300000e2615000031321000059b0100007bb0100034a3500003c92050000c47120000f262100005ca610003483040001fae010001756520001e4a3200011537000014c712000220f5400017d221000163b0100029010000023c6050003cb2200001e335200032420600008e74300028321200037f3050000b7f530002c3370000029b6000028a330000260614000087742000341b40000084732000220e510000e6360000011715000038221000035a200000721010000f13400000c661600028236000013f2120000b7f050002f92050000066040001403510000d32120001e33620000073710000ce331000084b0100010da4000007b75400024fa0100012d27000029a370000422370000323270000035b510001b93130001e837000005cb4100026f2410003d33600001473620002bb3040002092400002af25000007273200007b7610000872320000b7f4300012a2320001aa3500001cf60600013d2210000b7e53000220e4000006e74300005cb3100006c74200001c3300000712500001d53600000cf10100000ab020001d8b53000029a600000a13200001c23620003ab3240002833730000da760000063743000072a410002567200000ea761000018b2100017233400042020400027f37400019910100002c221000035b41000322342000006b5000024fb010001a630300009521300005c7320001c237200027937400016a7210000597430000533500000f2a52000016b610000da3600000187040001a7a240000d8b0200023ca21000087a15000084a310000363120001d53400000802210000297210004023500001fa63100019ca430003112500001603010000a132100041f2050002205000000b7f2500010f207000157225000018626000162360000422305000260a5100002820400001662600000730100011020200026a371000018604000144b500002683730000fa31500000424300018fa24000245216000006b100000962030001583010000f420300002d2430001913610001527260002ed3700003767210000252210000b7623000220e50000049221000144b40000220e3200022a37000025f374000185a5100025e37200025d3630000db62600025c3310002823700000f837000025b3340000223610000f93120001e027000027e34000001161500002971400017fa510000cfa6100025437300025337100007b6140004322040002292120004113700000ea3140002c82050000352210000cd2120002b9216000199b010001a9206000029b1000010173000007b33200013d323000220e240000d8b0400005a3410003027030000bd3040003bfb2100024737400001874300033e3210000043130002453750000e2715000175a5200000c361000016731000115301000310a040000033200001ae2700000eaa510003903600000f521200038c2050000e271400035632400023e3130000b71010003d335000000a7210003af2050002cc37000005a20200013821400025062000023b7030001a53300000067430000df3700000de3700001c7206000084a410002d63500001447030001856060000067060000603210002251010000db7210000bb20400027ba020000876320000a423000023331500023233500023137400016aa640000872140001243120000a03700000bb20600005136200022e3310000aa6260000c66130000f2a4200020a26200000b23000022a37200002a361000089350000121301000205221000252350000052331000051313000252340000163a620003a4a210000c46160001532520000ed31300022237100020125100039c2700001c027000002e3120001fa24100010161400003021000021f3340001c83500001623700000303700001a634000005832100014a3310000f06200000b5305000211b0100012cb150001f422300015d36000011230100021936300003a3210001103230001f8204000084b610000213120000c6a14000152a540001fa1000000167050000181000003e7a010002133740000343130001512500001ec263000261b210002123730001cf6030000ac2210001e92520001a470200015d3700000ba36200024130400018c2300000bc33000026836000014e35000005961300020e37400035d3300001d2a02000144a5100002f3700000cfa430000f52040001ac3120001fa505000084b310001856030000963210000073320001082100003027060001faf4100035e3410000e77120004023400001f2340000140a240000f93010001f82050001b53430000c4612000018b050001e42320000b7501000138a240000cf6510000eab6100025e32100012d240000084b510001f73730000492040002243600001f637300014a3700001592040004202030001f53620001f43750000e9a510000c46520001f23740000ed3010000982210003a13040000863400000e2b320000356210001ec3750000116130002cf3050001ea3620000352200000813040001e93740001e837300023c7050000542700001c72610000dab600000c13120000ba212000126a540000d52030003f934000002a31500005ca51000006b200002713700000b93010002cc350000175642000319260000199a010001043500000213030003003210000b12030001b02120001bd2120001123410001e237100023c603000113270000163a610000523210001e0374000220f500001de37100007ba020000d33010000563500000de3050001dc3740002b33700003483700000663050001f42030000383210002b77210002683400003232500002953210001b02030000973130002b47230002ad35000036332100004423000001b340000166240000072a5100017f7600000116340001d33620000f2b3200008e75000007b10100006ea020000d22100002843400000c67260001cd3750001cc3130001153510000c43010001ca375000405a200003533720001123620001d72030000b7f510001c83140001c73740001c637300039037000021c3150000e3301000233313000250a6000019d2530000187030002ad36000007b36100005132500027676000008136000002a3320001063300001153610003863400000ac2040000d0b610001123720003a930700012224300023c6130002567600000f13210000b71040001bd3740001bc3240002553130003c72300000972120000af1040000f7a5300008e7040001386150001443210002ad3400001b73620003802700002e720600025e304000406b300002e43400002ae7500000f2a02000059714000072b320000992060000402070001432050001b037100016c2210001af3730003483050000b1225000029a3000000610000039c2040001ab3630000922120000eaa610001997160000e271600003c3700000dd33200001161600037022100017c2630000e9a520001a4363000326a130001a92050001a33740000e7a530002f337000022d331000230b630002e976200018171400009730100019f3620000c471300019c3620000c737000019b3710000b7e24000057a0100019836400013d20300022d34000008721500004320200017a21400009630100019437400002a37100006e7100003aa3400000dba140000daa230000083200000d8a25000029a3200019137400017a2040003bc3500001167030000d935000019037400018f3630001752520002e43700000eab510000563600000213700000cfa510001c922100017325200018c3730000d1a5300003a3600000d0a530000cfa530001883730002ea35100008030100031c7210001c235200007e30100032120500027920500016c26100007b7320001c92500001e63700000183050001823720000c4a520002fe34000017e3120000117130002b0a010000363020000c47160001c92700004283600002b1207000220f2000002f3210000d830400017a3730001793620002f73600002307240000356200002ea34100017837300007630100034a3400000162210003322320000fa34100015f243000022301000140b510001763310003d62040000151000000afa530002b4724000264b300003033410002523700000b935100014b2510001733730000aaa150001856050000832100003bc3040001f5b62000059716000006a5000018570500006521000015425100004920500039035000016e37500019960100016c32400016b3730000fa3710000b936100000c30100014626200013810100025130500026837000016837400004521000006e1010003c33700000e91010003bc3600000cd203000144b600000d93400001653740000403030001406140001fae0200010174000035122000031833000013925100041630600003830100015d334000021302000152b030002997610000ea36100002321300008ea64000387361000159373000137232000042304000087a34000072b6100001e3400001543740000111010002aeb040000cfb4100010321200010334300014f3730002d82300001ac22400014e3730000e233200014a3710001483740001d3a4000007ba3500016320100002030100009133100007e3120002843600002e720400012a2350001c1b0100002a3140002663410001d53700000d73120001f92060001433750002d6370000072a530003267320000523300001c4b64000141373000011716000237a0100008eb510003c820500006ca540000cf64100038c20700031c74300000f3010001e63500000d8b060001033020001cf100000063a5400011a2620001373740001cf6040001102210001e4a010001123120000bc3210001432700001b7b620003aa7400000167030001343640001423030001333740002622070000d33120001313740000167060001693400000c464200000430100009130400000321000001161400005e350000059a14000057a240000c13310000ea10100031b24000012b37400016fb5200012a37400013a3520001293710000393030000583300003192400001283140000e9b610000166210001a4b630003e2b0100010623500005e3600002a837200023c1000000c830100010324500013c24300016c2050001233740000ea714000198b640001fae0300035b34000012b303000196b630003f7a0400010122400001330100022a34000011f37300011e36300031735000011d36300011c36200041f20600005a22100011a3740002b12050000a53420000ce36000018fb6300017f3600000bc3230001183740003e2a0100011737400025072400034e37000012f3020002172400000c62140000fd1000001143750000d0b410001d8a010000ba30100028ca130000ef2520001c634000005a2430002a9303000084a210001c720400010d36200010c3740000b1301000029a610000ec3400001083720003ae3060001faf0400001233000003931300002230400019c740000106374000264a400001883120001053350000d620200010433400008e3500001967200003493500002e76060002c73400001441000000023400000876140000393050001013630000dc31300007520400023b7610002693520000a23010000eab13000018a140000d9251000185604000016a530001913320000f53750002b63210003d627000001660600016c20600007f3310000d525200009a3010000f33630002307630000a033100000aa420000cf2510002e7a060001d535000001e370000030232000006a540000f03630000ef37100006e61000008a2210004023700000ec3140000eb37400011d00000025a2030000e83350000c42520000bd30100034110000027e3500000e63740000e5374000240b010000bf2630000bc3310000e3373000092205000170370000264b400000b93410000e037500030f3720000de3720001123520000e63700000a034000010d00000027a3420000d93730002b4753000077301000138a02000185a060003212700000d733500008ea500000d63750000b32520003483310004023600000ae2410002843700000cfb430000291000002f33400000d237400005137200028824300008e3210000d13620000f83600000523600002f737000011cb420000ce3720000cd31400003b35000008eb030000187210000a02100000b71000000cc3140000cb3710000fe0000000167250000ca37500006a30100025e3500000fc0000000c83140000c73710000af10000021e2300000a326100001a22000012325000009f3320000a62430000b03700000c53740000413430002f7304000237b010000c33710000a02350001623040000dc2020000c237200036d72100009b2500002f23700000c13750002622050000b75050000bf3750000b7f010001f57620000982630000bd3730000f00000000952050000bb3350003f93700003f4a0100023f3510002997430001173500000ef3700003892030000b93740000b83720000b63620000513010000b43740000b337400005030100008f2520001a46400000952150000b03710002f73500000ae36200004a3010000912150000ac3750000ab3720000aa32400005d2120001a33710000a931500005332100004130100007bb6100012222600012f3430003722050003f93600000883020000a53760000da0000004033500000392100000a43750004092050002b33500000a33740000a13350000a037400009e37300019137100010175000009d3740000703010001a920700002e30100002d30100009a31400007325300003c30400006e71600005d2030000983240002d82040001a63050000d62500001aba500000f92240000953730000943750003d9b0400006f21200005e34000002330100005f2400000913340001017130000903750000203020000d627000018c27000011db630001c720500011cb6200008d37300008c37100005e2530000f633200006e61500008a37500008932400008831200016a72300005d26200017fb6000002d2120001f33600000223320001447210000853730001c476400008337300008237300002322500008133200007f37400015037000001130100007c32300028235000005722400020337000010db620001fa50000038633000001171200000d30100005322300007833400005031300027523200004022100008e7250001b7762000264a300000a93020000f42210000763740000753730000743150002e7a040001d026000019e2070002b330400007337100015c72300001870600042236000004325200028435000000c33200007137400007037300006f37500008e6030001f237000009920500006d374000101b6300006c363000219a4000025674300006b37100005c73100006837200004121200006537500001870500007e35200029236100018c20400006437300002e2120001ce2210000613720002de2120002262720000603750001a476300005f37100005e3740002b336000029233200024d74200002d3140001153320000cfa0100002f25300002d26200008024300009130600005b3710003a62500001987640000583740000573630001967630000f0b6300024d7510000563740003aab400000282050000c6a0200028137100000431200005337400005233200022010000010337200002026300004f33100004e33500004d3730003cd27000004c36300004b3720001faf03000196a21000022235000049373000048334000047314000101720000057721000306221000281332000150360000046313000045371000245206000044374000341b6000004337300004237100035b37000003f37400014f20400003e31400000520200030210000034330400003d37300005634000000660600015035000001425100003b37400003a374000264b600002eb306000039315000250703000220e20000010241000037315000004212000035363000035b31000034374000264a50000033375000264b5000003237400005f25000003137300000c2350001492210000d1b6200039c20600002f3720002cd3400000d87040002e7605000163b0200024135000002c3240000a931200002b37100002a37300006c0000004202600001a535200002837200002737500031062400025b3050000e63500001fb32100002637400002537200004f33000042025000002437200002032100021e22100004b22100025636000001f37300001e37400001d37500041835000001c32300001b31400001a3210002683500003b3b01000018b1000005700000037b3700000173350000153630000143730000133740000123720001c3a010002a72400000d521200040433000000f33100029837000034e32100000e37400000c37400000b37400035b36000000a3630001aa3040003bc3320001aa306000310725000008374000144b21000386370000063b2100018d3130000a23260001fc23200000737200000537500010e34000027521500011b3600000183210000033210000b435000000237300002623100000137300000031500028b2400001ff714000044221000016724000152303000405b200003413300001a7b0300000b3200001f5743000264a20000220f410001b7a5000012d20500015c724000084b410000186030000a332100005ca31000220f5300008e7210001c1b32000341b500000b7e0300023c2210001153710002e76040000af1030000b7f1300025f2050000c67140000fd1040000067030000b93320000290000001d8a610000a632100025934000021171600016fa620000e2b0100014c763000220400000101b6100017b3120002a2b010000042020003a410000029231500029961500002137200019e2050002123510004203720000c67130000b7724000220f310000cfb53000220e410001811010003b3a510000180000000172050001c3a510001e47150001df742000029b30000199615000199b030000a62210000167040000160000002c61000001a53120000a032100001100000008e7600002b0a320001d874200008e3030001c1b610002c6b6000000a0000002813160001ac21200006e61300005ca410000060000001fd22100005a22600017571400038c2060001413400001cf6050001cf743000181b510000a03500000693320000e77160000ea7510002593060000e9a6100006cb630003f73620000393070003143400001fae4100019870300006e71300003c3600002c8207
  | 7 => 0x5b50000001a40000018b2100002d616000007103000008f02000009705000010104000043703000029a6000001ba6000001370400001f70600001fb7000003910000000f723000035e06000016721000042100000006b7000000871400000ab5200002de03000016100000006b7300003f10000003aa50000005b13000020606000019a5000001477100001c70500001760500001c60400002070300002f10000001377100000840600002ea21000004b7400001b741000018b6000002fb6000002137000003fe3200003f505000022a70000002603000001a50000027a4000001a753000003b73000016b60000002b2400000d70700000f76000001272400000ea7000002577000004236000001de4000000270300003e374000043b70000002706000009723000044b5000001974100002e62100002660600002760600000132100001874100000db5000003ab2000003d374000001b2300000eb60000000b73000026a2100003c373000009605000006725000005b30000012703000021b30000013a2100000e72100000660600000f30300002661600000810100000bb50000008405000007105000021a4000000134000002f721000029a4000001d10000000750000000bb30000024606000017753000013a04000025b50000006704000005b20000018740000011101000003a6000000aa3000002d30100001a70500002662100001437000001076200002fb21000008e40000035e6300002c721000023b4000000c10000000070500001470400002460700002b70600003a373000015221000016753000010500000006703000035e05000010101000035f0200000f72400001527000000260700000e72400000d72100001df3000000c77400002d71300002fa51000020a51000019a70000003b7000001fa40000012704000023b30000025100000022703000037b5000002d712000005a1000001270600000b77100001910000000a77300002e606000020617000000200000008e50000001721000037b7000000960400000ab60000039a7000000db6000000972400002ea5100000fb05000040602000003b5000003737400004110000002173000002460400000ab6200001ca7000002562400002e603000026b52000003a30000000100000005a7000003510000002374000000e34000000960600002d71600000876300000670500000f70300002672600001f606000007762000021321000008e45000001730000021b70000035e4300003550600001eb6000002770300000470300003960300001560300000e70300000ba3000002572600000840400002373000003e100000008102000018a3000002e10000003437200002770200000710100000f72600002cb70000035f54000014743000001b21000013743000035f4600002cb2100003e60400003550400001960600001e66000000610000002260600002de0600003ab60000000604000008f62000033362000006a7000000677300003fe01000026713000005713000012753000041b60000004b40000023b5000000d604000027706000008403000004774000006a2100001d64000003ab7000001110200001564000000377300001c100000002724000020301000014b70000001b1000001173100000ea50000040604000005a60000008f4300001322100000eb5000000ab70000014100000001723000013706000000773000017a0500001010200003550500001630400000bb2000003cb70000012100000008e42000015a70000024a6100003300000002060300001a100000010731000037703000025350000021721000020714000021b6000002fb40000022a50000008e1200002536000003660400000aa40000020713000006a0400000850200001470300003fe0300004070200000f75300003136200000aa72000001b2000002de6300000d743000030373000001b60000002605000008e60000004b2100000c75300001fa50000013603000008e32000035e5300002860400001ab6100003cb3000000660300001b10000002de05000023750000003321000015a2100003ff0400002df02000020717000022a20000008f6300001a71700000b73200000a72100002c605000019b5200002de4100000cb7000000d70400001f602000008f30000001100000009753000038a5000004370400001fa5100001970300001c605000003b4000000810300001ba7000000710200001de60000008e02000034b72000001a3000001da4000000670600001fa7000002d61300002060500002670400002de1600002860500003100000003772500000773100001270700000260100000c70400003860600003aa40000017670000033b62000001330000035e0200002d10000000f36000000c60500001162000000970400002e37400001df20000002221000001a7000001ca2100002de4300002d50600000f627000014616000008f52000032b03000044b6000002660400000674100002c37400002df54000005742000008f6400000da5000000310000000960700002760300002fa4000001435000001fa3000002f370000005b1000000475300002df4600002b37300000f74000002d50400002a361000001b50000003721000004760000006221000008f42000008e52000009621000002753000001b4000000a10000001bb5200000460500002fb50000003a4000000f770000029b4000003ab50000017100000029373000043b50000028323000001741000040b60000000742000035e04000025330000006a05000020302000005a40000031b6200001960300001562100001d630000030b7300002b606000008f15000026a50000041b4000000e62700002fa6000002d50500002177000000cb1000003f50000002a000000035f0500000861200002637100003cb50000008e30000031103000002604000028607000022b20000008e6400002df1300000aa6200001720400000aa6000004275000003ca3000000460300002ea7000000f305000025373000003b2000000432100002432400002800000002df12000013726000012b04000025b60000015b4100002cb6000000c70500002061400000b10000000fa6000002337300000c703000036a7000000810000003ff0300001320400001de32000005a5000002de5300002237200004370600002110000000662100003da7000002460500002c70300000620400002010000000eb4000000960300000563000002df1600002660300002eb74000026000000002a21000015a6100002137200001de25000021b2100002610000000bb7000001d240000024603000013713000010106000012b06000020321000025000000025340000024000000005b7000002d402000009a0500002cb7400003ca50000042b0400001f37300002fb7000000060200004070400002bb7300000aa42000022b7000001d505000005b4000001a70400002ab6100000b67000001df4000000d703000008e1300002200000001de2000002d10300001c221000008500000008f1300000a65000002de0200001d36200000fb70000005b60000038603000021b5000004235000001df4300000ea60000040a50000021000000002621000029b7300000cb21000028b2300001df35000008e6100002a10200001d503000038a4000000da60000001a6000002000000001c374000025723000013621000015a6000003cb60000009221000037b4000001f000000040a6000001e00000001670400003550000001b37300001bb31000008106000003a5000000710600002220300001a324000020b5100000410000003ff0500000971700003da60000038a7000000a30200003ea05000008f5000003aa7000001df50000036603000042770000004360000019373000025b7300001837300000bb60000024b2400000810400001d50400002410000001ba3000000710400002de0400001360500004230400002d105000023b7300002d406000000704000003b21000035f0400000ab32000039a5000004310000002f770000022b72000018340000004a7000001770600000c706000023370000008e6500000ea6100003a340000025750000008e6300001670500001b00000002a10400002df0500001df21000019221000040b30000008e1400001737400003e20500002860300000620500001a00000001fb5000000270400002061300002576000003a74000002336000000fb6000000aa5000002310000003622100000850300000aa52000039606000020b0100001900000003ff0200001800000000472100003810000001632400002de13000015240000026a70000008f6100001df2500001fb73000022b50000033701000039a40000014b50000001b3000001db62000007a5300001d40100002df4300000070600000c60400004237000003d60500001e10200001df60000042b0300000f34000001310000001960400000210000000e10000001970600002070400001537400001460400000523000002c77400001cb7400001600000001a61300000f370000009a2100002b77300001810000002a761000006a24000003b6000001bb7300001de30000005a6400002537000000ab40000014603000022b4000001962100001ab2400000c32100001567000003d604000035f06000040b50000004a2500001d406000018b3000003fe02000015b60000003a5200003ca20000014371000029773000014770000020723000019b73000002a75000018b7300000a64000001337100001c603000025b3000002777000001720500003d10000001fb3000001fb40000015000000001a64000000a0400000f10000001232400002362400003ea03000044b40000023b7000000eb7000001632100001e10400002d50000003cb40000017b7400002677100000f705000021b4000001d10400002e22100004230300001760400001d40500002060400001b60400001760300000920500002573000003e61500000bb40000025773000000603000020724000035f03000005a20000021330000037100000000703000037a6100000e321000013604000016b24000023a5100001670700001a60300002377300000660400003e20300002df04000015b7100002622100001036200002f321000000a7000000fb0300002277200003862600000b270000016b0400003db6200001a72300003173000000a250000008e4300002334000000aa32000042b70000021772000040a70000025b4000000f32400000e32400001a60500000d321000018a50000023b60000011000000042b5000000c374000020721000015b50000036621000008e35000043770000015b7400001230400002333000001d50000001727000001a606000037b6000000ab4200004410000001f77300001c62100001832100000b37100000a37300001360600001bb71000040b70000040a30000015a50000010000000025b7000002e604000009324000018b5000001d762000003b3000000ba40000037a5100000850500001de3500001e101000042703000035e03000009706000014b7100002574000000ba6000000836300002aa0200000f00000003aa6000001d40300000e000000013b7100003aa3000000736200001d10100000d000000008f1400001470600001230600003ea70000000605000004b6000001c774000008f4500000850400001de50000012b2400001a60700003e60300000e74000002260300002c10000000b00000000a000000016b2100000270700001df6100001b77300001a724000042b6000001c60600002df06000000b7000002860600002c70500001d40200003fe0500002f70300003ab30000002606000008f40000009100000013a7000000637300000aa70000036a50000005313000019a2100004270400000d607000019773000006605000018773000000204000028100000004374000008f6000000700000001670300000eb21000018b40000022706000044b7000001df3200000337300003ab40000018721000041b5000000232400000850100002c32100002cb40000010b6200000174000002670600001110300000ca7000003e60500003cb2000004337000000ba7000000ba5000003e60600000ab3000001de3100000ab72000001323000037b4100001777400000037300000c61300002335000000c603000011b20000015b4000001de4100002060700000fb2400000eb2400001a604000012705000022a03000010103000008f3200000db21000000702000001b70000018b70000005000000036a2100001771300001d501000004a4000000cb7400002df0300003ca40000019b7000001f70200002ca4000003d603000000606000017a70000016724000041b70000015a4000000870200001ba50000017606000008400000003000000017a0400001de2100000bb7100000ab7300000200000001bb3000004276000003fe52000013705000004705000041703000008f35000036100000009b2400002377000002f62600001df62000036a60000015100000004a6000000100000003ca7000000d10000000000000003fe0400000270500003ff01000033a4000000a10200000c72100000ba20000008b6300001d10200000fb4000003ca60000007b6200002376000000840200000a240000011105000044b3000001475000002da4100002ea50000015774000005a3000003aa20000022a40000004b70
  | 8 => 0xe52000000e31000000e15000000e32000000505000000361000000f43000000f35000000503000000000000000504000000f12000000f10000000e42000000f15000000b61000000400000000102000000406000000104000000405000000e12000000f32000000761000000e35000000403000000100000000402000000f60000000401000000f31000000e30000000f62000000e40000000500000000e10000000f61000000502000000101000000720000000f42000000f50000000f63000000f30000000e50000000f45000000e63000000f52000000e41000000f41000000e64000000106000000103000000e65000000e62000000e61000000e43000000501000000f20000000f64000000a42000000105000000f40000000506000000e45000000e20000000f65000000e60000000404
  | _ => 0
def Z_I (s : ℕ) := bar 103 (Sgen 103 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_3_0 : span (Z_I 3) 24 0 = true := by decide +kernel
theorem z_3 : span (Z_I 3) 24 0 = true := h_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_150 : span (Z_I 4) 58 150 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 208 0 = true := (@span_join (Z_I 4) 150 0 58 h_4_0 h_4_150)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_300 : span (Z_I 5) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_450 : span (Z_I 5) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_600 : span (Z_I 5) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_750 : span (Z_I 5) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_900 : span (Z_I 5) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_1050 : span (Z_I 5) 27 1050 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 1077 0 = true := (@span_join (Z_I 5) 1050 0 27 (@span_join (Z_I 5) 900 0 150 (@span_join (Z_I 5) 750 0 150 (@span_join (Z_I 5) 600 0 150 (@span_join (Z_I 5) 450 0 150 (@span_join (Z_I 5) 300 0 150 (@span_join (Z_I 5) 150 0 150 h_5_0 h_5_150) h_5_300) h_5_450) h_5_600) h_5_750) h_5_900) h_5_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_0 : span (Z_I 6) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_150 : span (Z_I 6) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_300 : span (Z_I 6) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_450 : span (Z_I 6) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_600 : span (Z_I 6) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_750 : span (Z_I 6) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_900 : span (Z_I 6) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1050 : span (Z_I 6) 150 1050 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1200 : span (Z_I 6) 150 1200 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1350 : span (Z_I 6) 150 1350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1500 : span (Z_I 6) 150 1500 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1650 : span (Z_I 6) 150 1650 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1800 : span (Z_I 6) 150 1800 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_6_1950 : span (Z_I 6) 114 1950 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 2064 0 = true := (@span_join (Z_I 6) 1950 0 114 (@span_join (Z_I 6) 1800 0 150 (@span_join (Z_I 6) 1650 0 150 (@span_join (Z_I 6) 1500 0 150 (@span_join (Z_I 6) 1350 0 150 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350) h_6_1500) h_6_1650) h_6_1800) h_6_1950)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_0 : span (Z_I 7) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_150 : span (Z_I 7) 150 150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_300 : span (Z_I 7) 150 300 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_450 : span (Z_I 7) 150 450 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_600 : span (Z_I 7) 150 600 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_750 : span (Z_I 7) 150 750 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_900 : span (Z_I 7) 150 900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_7_1050 : span (Z_I 7) 25 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1075 0 = true := (@span_join (Z_I 7) 1050 0 25 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_8_0 : span (Z_I 8) 69 0 = true := by decide +kernel
theorem z_8 : span (Z_I 8) 69 0 = true := h_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_9_0 : span (Z_I 9) 1 0 = true := by decide +kernel
theorem z_9 : span (Z_I 9) 1 0 = true := h_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384587680026668246651021824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 103 9 (fun x : Fin 7 → Bool => (340282366919384587680026668246651021824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (9 : ℕ).testBit i.val), by decide⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_8 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_9 i (Nat.zero_le i) hi
    )

end Leaf927

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384587680026668246651021824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [8, 12], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [15, 14]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384587680026668246651021824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_109343__k10

theorem PEqualNP.Outside.V_meta_109343__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384587680026668246651021824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919384587680026668246651021824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_109343__k10.upper, PEqualNP.Outside.V_meta_109343__k10.lower⟩
