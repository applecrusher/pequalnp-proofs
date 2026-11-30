import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107701__k10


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

def rows_I : List ℕ := [6, 7, 13, 14, 14, 15, 15, 22, 23, 24, 25, 26, 26, 27, 27, 28, 29, 30, 30, 31, 31, 34, 35, 36, 37, 42, 42, 43, 43, 44, 45, 45, 48, 49, 50, 50, 50, 51, 51, 51, 52, 52, 53, 53, 56, 56, 57, 57, 60, 60, 61, 61, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 76, 76, 76, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 98, 98, 99, 99, 100, 100, 101, 101, 101, 104, 105, 105, 106, 106, 107, 107, 108, 108, 108, 38, 39, 77, 46, 78, 47, 79, 54, 55, 88, 89, 58, 90, 59, 91, 92, 93, 62, 94, 63, 95, 38, 39, 38, 39, 46, 58, 47, 59, 46, 47, 109, 112, 113, 54, 58, 114, 55, 59, 115, 54, 116, 55, 117, 58, 120, 59, 121, 62, 124, 63, 125, 77, 78, 102, 79, 103, 88, 77, 89, 78, 90, 79, 91, 77, 78, 92, 88, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 112, 113, 102, 114, 103, 115, 102, 116, 103, 109, 117, 120, 109, 121, 110, 122, 111, 123, 109, 110, 124]
def xs_I : List ℕ := [0x39b9966661cd9ccce2d959656619b9966660cd9ccce2d9596566, 0x5e0be78782f1e555fc7ffe79fb1e01e78780f1e000fc1e7e79fb, 0xeabea7f80755ff0f24ebff81ffe03e07f80701ff0f00e19f81ff, 0xffd002aaaffebff048fe1ffe7cffc0000007fe0ff000fe1ffe7c, 0x95655ffffcaa0fffff141fff80000007fff8000fffff001fff80, 0xfffffd5550014fffffffea29abfffff80000000fffffffe00000, 0xfffffffffffffaaa938015d654fffffffffffff0000000000000]
def pool_I : List ℕ := []
def NN_I : ℕ → ℕ
  | 4 => 0x13
  | 5 => 0x117
  | 6 => 0x547
  | 7 => 0x444
  | 8 => 0x45
  | 9 => 0x1
  | _ => 0
def HT_I : ℕ → ℕ
  | 4 => 0xf1d7f58fe0d3cb65bb99b52da9811d4ba180c4f99493b0e18f7ba00d88d3b2f085e0443d7bf455187a2f1c3f76ba68a9733f193a4f05de174842480c450c24882bc25bd22871cb800ffca3c6
  | 5 => 0xfe92285efe1d656ffc9eee16fb0e4f94faf01e2afa4f2269f9c7f584f82f4d6ff6c769c6f612b670f60e69ddf4abc1d6f3d6cfecf34d10aff0af0cc6ed63a738ec3bc43bec2e14c3eb8bf91de9eef100e9ccd219e8e2656de8d0fccae880100ae835758de81a5fbae77bc50fe653ceebe5e6808fe580711de427b434e2c81cfae2ba0a94e267a3dde16ea645e0c3a39ddf83ebb3df592767df550267dedf85f4de37733ddab44301da26829ed9da3004d9457b39d7fbff95d6db8054d6af7d8dd64cba57d61b84fed39db139d39108dad32edf62d251db60cfc190c6cf2002bbcf0cb224ce80b24fce1a3213ce0885fdcddf29adca5ece9cc944f9adc8a4a0e1c7edae38c7bffe2cc77c140ec7265667c4afb67dc37d0fa9c34cb433c20813b3c1e25d31c13ad43bc06d6d8fbff47affbfe97224bfc3178ebe38a983bb8154a9b9beffa6b87b9521b7d13e46b7a6a9ccb75fc524b614b35db54234ecb4aafda8b2f469dbb154ba9faf73f12baf43776baefe22caadee976dad05d7ffac1242aaab97d21eab1bcf8eaaf2d4b3a8f1142da886a0f0a7e56b84a7ccb155a7a7fea2a6c7956da56395e3a36770afa34f69a3a26c2007a2171b3aa150f721a013fb519fde9a849e9f60969e56d5289c0f7a4c9a885fa19a1f63ed99d8638899bd2266993386d998b31f8a959d73e695249e51946b489d943a20eb9326091c9301c328917f323390cb39fa8debf08c8d7a18db8d436a008c94b44a8af12de38a9ba16689b804148868aaa58838501d881f97798577703f850b3c0983fedf7a836a1be980bba163802420317ee24bbe7d21682f7c616c637be1970b7b53ccfc79a5110f77c2d97d745c627f744f68f273dafbcb73d8472e7268c8b47224d066720ba23871a2820e70a16e7270639a626ef686446e7b171e6db84aa36c5c0a2d6b6ac77c69282801681e51e164de0b50647c24c4627ff4da6207545f6152595f60f93ccd5fe1a33f5e1c02c65b5695cd5a055b6b5966235c5688f8235669ecb5554322e95506cc7a54ef152e54afe61d52cf021850cbeda84deaee014ddfa0114dd35e774cb122174b2748534a5a97204a3daf2449c4c7df499172fb48919157474450a346db81cb46d4a04742e3ff5a42133655420156df4195addd4169a5b44138db2e4084635e3ecc3ab63e5d7ace3ba91af53b7a08883abe2abd38e4261638c696c73616ef403614b1fe35d33f0235b88f5a35612c38349c6c1934835cf0341c49ff33378e4431de628f31582aa02f1593032d294b502c9902f02bac61622ad7c83c2a305ada26d959832658c4cb217b729a213d32b020c598542063ba5d202681381fe5cc791c5ccd711b875d101b1267ed19bcf20719129c061890a5f317e3418d17adf3221651c17815fa571915ec2f5114b800ef14355aec11b04581119efa7a11987b3a1097366e0fea554e0f2dd0eb0edfb3980eb6e2180daf38370d7581bd0cec84e00cbefa130c35029a0c1996c20be1e6180affee900a6a4bec0a56650a0a522654092f9e9807dff93b0744a047064727b40139edef00e03455
  | 6 => 0xffcc4625ffbb947effb97602ff8a2775ff37c043ff2aa268ff03477ffeaf0f91fead8771fe92285efe78c2f4fe42dcecfe361df0fe1b2332fe06a361fdc21444fd9afea8fd63fda8fd5966f9fd2a950ffcfb52e4fcc406c4fc85bc6cfc8114f6fc80fa1efbb8932afb7d32dcfb0d2a39fb0a6cbafb08f6d6fafd56affaf0549dface1ff9faa223b2fa627367fa4ad31dfa1ea862f9e8e8d1f9afbf80f99585f2f9636730f9289157f91175f8f8face50f8b1aac6f86658caf8543d64f83cfa4bf81a651bf80eb897f8085ff9f7f00e47f7e2d24ff7acf74bf745f2d4f701b4f2f6be3434f6ba544cf686ab82f683a4adf64e42a6f59c0d93f5954f0cf57bf19ef5051927f4fcb017f4ec5ac7f4e5977bf4e06dcaf4d6c14af4ba704ef40f9c85f3d7d6cbf3897d98f349c968f2f49664f2dfdd9df2cdaa0df29f6ecdf2724fe6f1f2deb1f1e590d6f164f852f158c1cdf119e68af1049f23f0de5141f03e342af0368ebdefffed28effe5c0fefadb4b8efa6df08ef8499c8ef27c719eeb5df53ee94a92fee53bd9bee51ba73ee420632ee3fe6b5ee24875eee1abbe6edecb327ede3b31cedc797e8ed89bd62ed78833bed578e56ed4f4d89ed3fc52cecee7dc5ecdf44adec8f1fa5ec4b4b8aec4b1809ec0e1490ebf673abebe762c7ebd2a56beb7280d9eb71bff5eb2b3336eb0ff214eaeb0736eac87397eab8d25ae9ecf26ee9d641dfe997d13ee98d3ce4e9805444e934d956e9081621e8764a32e84e091be8281645e823534ce7efad9ce7e345d4e7ca17a6e76d6640e7452aeee738efd3e731b690e72776a7e725f422e71bbabee6efe3ede6c21b13e621f449e5e89da6e5e10586e5aa5c57e582ac33e4b0a4bde4ad1c3ae4abb2fde478d8cae46a94e8e451f125e451e8d3e43e5e1ee3c2e88de3bcb04ee3ad667ee3554604e2445226e23f21afe238872ae220ffe5e21cddebe1f12114e1950010e16f223ae16eb773e16ea645e14096b0e1293ceae10f1c81e0f9fc18e0b89c14e049460ddff93dc7dfef2a28dfcedec4df2b06e3df1ee2abdf081b00df03a189deffa613defeaf87de62730cddfe5c52ddf99eadddf3ca7eddd5652cddd37b9eddb3c41bdd00b87adcd328d2dccbb38cdc70a8f6dc39ead6dc0f400adb60a065db5316f6db376f5fdb1acc31dabdf982da77fa07da3a9a32da1a54acda15a3bed9dc76b2d9ccc479d94527c1d8f08a69d8beef4fd86c883fd83bda10d802c6d3d7e15523d7bfe9f9d7ab230fd798ee7dd73b3ea3d69814f1d682308ed668f2b9d654dd2fd61fb37cd5fd8472d5fc57efd56fad12d534e746d4e8cc4ed4bceb97d46d8d5ad45164cbd45136e0d43623a9d3d3a5f8d3b164ded2412c40d1e8c603d1740b19d14707bdd11b2eadd11a377dd117dbb7d1018a70d05d9880d057e825cfff7fa6cfe81b3ccfb77857cf86e77ccf766f02cf544fdacf5102eccf4825decf32ca4dcf2498cacf1af0deceac7997cea71e38ce896479ce7437ddce218a6dce0bb152cd9f0a5fcd40079dcd36cc94cd0b8102ccdd9294ccb29ec4cc9963edcc540797cc388fcecc286223cbba55ebcb9ad862cb93eb46cb4140a3cb38befbcb2a6d85cb25367ecb0170afcae67583cacde543cac541e8ca95d87cca84e20eca5181fcca2c082fc9dd092bc9b88bfec98c98d6c9455e9dc8f221bfc8b8d67bc8b6dbd1c8b09b0cc8af0408c8acc840c85aeb72c78d7337c70dc67cc69657b5c63dccf3c62b3828c60e2c70c599b319c596c07ac5445c4dc501ec23c4a9af8cc487edabc486d1fac4530cc8c3d2ded9c3a5508fc377a014c373d355c35fdc0bc35e71e6c345a16ec32c3778c2e7ce50c2ded22cc2dad343c26e1441c267e752c263b786c24330b7c206cbb6c1e520e4c17cf7e6c168d120c11c1642c0f287eec0362e41bfacce9bbf875728bf833d4dbf0b90ccbef5cff0bef58911beeb9032be932b8fbe750fcfbe3f9cccbe1fa950bdffdcc0bdf58d95bde31d2cbd9ee841bd02c611bcca40edbcbd972abc654886bc5ae076bc20fb3dbbb24faabb7c9ae6bb4d49e0bb08ce7bbaf052bdba70329cba1f96e2b8d7b03ab8979b84b806eb0bb7f7297eb7d7c226b7a39a4ab79a6972b76b4f89b752215bb6f7509cb6e29269b6c0f988b67ac7ecb5cef472b5b2119fb58916c4b57fd0b4b570a75bb5612226b53c9fb6b532660cb52b921db4e416d6b4c439a5b4bd934bb4b31e3ab4aafda8b4a72549b46e6168b457c1a2b41a16aab3b60b22b3a5ec2fb2d2912db2cf4857b28a4339b25de943b22c8a1eb204b12ab1f39f95b1d38cdfb1a001a6b17fa7a4b11eeea7b10df0ffb0efa3e4b0d05183b0c665d2b0bbf78ab0b1469fb0ad51d4b03ff336b01c8df0afc09c21afb1b281afa45ff3ae4a8b6dae4a09b8ae08971aad941efead8ff38dad3a28d2ac9dd1a9ac84a37bac5b3287ac155dadabab7a44ab9749bfab34c9f4ab29f29eab23fd3eab1fe1f8ab0df5e9aadd0403aad5e48faab8f30aaaa3297baa730e0caa5ef9e2aa31b540a9d5cf35a9c40932a9c2a3e7a9a85e01a94648d0a91bdb45a9018143a885d3a9a853c2f0a84d3cb0a7bcbc63a7b72da6a76dd828a705ad06a6c45e6ca6c1d987a6c1474ca6bb18efa6a29559a69cfa52a673ccfba66ad585a661d078a6599c28a62f9f01a6066505a5e3c8bfa5a328c3a57ec7c5a552d2e1a54740c6a54034a6a528e18fa4b708d6a3df87bba3d0dccca3a3682fa34ae089a33ee1aba30d0d7da2ff1e86a2e34eafa2a2b56da1bf9268a197ebc7a1412c7ca120d536a1209729a0e72940a0dad4e3a0cfc6e0a0c9cbdfa070989da05ff051a04950a3a04101019ffd54219feed0489fd157c99fd13f369fa6ec6a9f83c25d9f778c8b9f19b3ee9ef526079ee973419eaca27f9e99a5b69e8bc5f59e78a8089e766cc99e0e5efe9d886b689d5fbab29d0a0f259d07483d9cc95ec69cbc94d89caeceac9c8796c39c842ed49c5b71ce9bb06bd89b890f299b7696b99b45af159b3fb4359b2038439b17978d9adf67b49ad434d49a9feb0c9a9cd5fa9a4d4b9d9a1afdf999e6166199d66a4999a3582398edf03e98972051985aebd498590b9d97c7fbad978600749741acad973baa8b971e6b2f97029766970194b696e9b477968fea08968d6a339669984f963cf28d962d39cf961f0c9d96126ccb960feca195f4ab7f95e4f6a695bc7ec695b341dd956323e1955e69f4954c82eb950da73594ee78d994c854c4945ff04f93df249f93ac7a3993ac3a3c93ac2e24937124fe932ab8a59326091c92cc792692767e9592687c63923bd00c9232e7639202a68691bb9298918157699169373b914a53cb9145d27e9106adb490e2edf890d0dd5b90a0bf9a909934ae901057a2900cf3b48ff0d0808f7fcdbd8f75ba248f5d92358f402e418f0b47028ecc17fa8e9550ef8e0c6a0d8da742058d8cde128d24dbfd8d13cf278c96b4318c8acfc68c556f398c20baae8c1482bd8bf56ed08b7ef7908b65d07a8b2a64d88ae5c3fd8a76765d8a33a7ff8a29123589b440c1892b1b9b88e10e8e88a5b8da884d274a8848aeb78839a3ff880dd1ad87b8a4f687a9e6a287a049338770be6a87243078870d311a87022fe986ec7fb086cac50086b024d7867f5a51864559d08611e14e85346cc585096ddd84f7affb84dc1197843dc9228431a8848403cc318400c7d483e3ee5e83c61ca183bdca6c83a3a8ba838841148385cca183816fa4833d5da5833cd22a831f7200830cc828829344c782617f22825a565182561b2381fd018081d6010281bd51e681a61f0a818d06a0818adde88189e54b81749853813a835980c0ad8c80be63fe80b9ba5980a73a7d8096e534808f8d4080766b1d8061732e8028c15a7fd9f20a7fa1a5027f8b55d77f689c037f48a0a07f0e13707ed7b5c47e85e6dd7e8369817de1b0a57d9e6ea97d63d4d07d546da67ce9277a7ce1a7e17cc2cdcf7c9ce01d7c6421207c3c75c27c274e717c14d5767be2cfea7bd9e52d7bac4bc77b946c027b832a887b6adf8e7b4e7c237b3147357b190a257af3c49e7aba892a7a7961337a5111d07a1241ce79d52b7f79a5110f7958f14878d23edc785518497821516f77ef8cf877ec9e4b77c92138773fc85476e3db20768983b57647705d76013b1c750d2bc874ce59d374ba82f77486ff1c746557657430252573f8f06773e12efe73d39eeb73d1bf7773c8b65973a324b8736bfee473666a097317f7c472ee8e2872715b9e7212610c720b3ae071e10f5971db8c3971b6b35b70f69365708a5bfb700d97dc6fe3131d6fbde08e6f79266e6f76d9fd6f39db236eeddbf86ee73a896ea44eb76e5c597f6e432b516e3c76b96dcee42a6d93c4d26d6b2a926d4de4116d409a486cda2cbe6ccf2f096c65379b6c61b1516c3f20c66c1fd8a66b6839b26b37d76b6b321f8a6afcf60c6ace1e876a7132a069c1279c69b38e7469999fc3696391996943f7db692d7734690b862268aeb37367f9d59067e789b567de046567ba803c67a250956799fc3a6794ba0a675da24b674ff0366749213966e6ea1766a8d23b666e5d1d665b4d47663980c2660c6e42660ad09d65e7c90565e11f6465c8023f65ba091f65a14015656d005b6531bd89652d13d065208661650bd9c364ef23b164a95c1d6493be9c647568ce64746f22646fee77641d7a69640224c563c5d57f6328298e62c510e262bebf5962968a29628853b5628733d4625e44c1621f26c16128530a6127c55b61152ebd60cddc3360b3addd6092d3cd609149c16058e710605433725fee137d5fae51c75f7cdb245f046f3d5e76b20e5e4dfd745dd8d52d5dcc4db55dc7a5ce5d2158445d1edd175ccedd995c530a9d5c52be3e5c476fa65c31bb5a5c12445e5b88608e5b653d1e5b6367465b4d875a5b4250d15b343b405af77e625ad0fa2e5a38c4085a055b6b59fe801259f28be859d95dba59d3d7e059bd3477599e3b66597cac54594caafb594835e75932c8e95914814b5911aa7f5911091858cf8cf05886926d586d9bc1586918435866b317585e5369581715df580793b657f7e3ba57e6466d57c9a7d257853d3d572527ad5703d2d356d9c60156bfc4a156b7b5a3568a399e56005e5355e32d09559dac75558b6930554b7e3355478d855529167155139b15548d8478548c84985482485d54758d755414713553fee66153bed060534e36fc533882fe52cc141b52aa6a3952a175ce5295938252883bd451851ffe515e845f513e55935102cc0050c28d0e5092dab5506e5372506565b3505cdb9550466db34fb0cb0f4fb050714f9acf2f4f6619b74f3102324f2dbb664f1824604f0591cf4f04f1bf4e9dd1ba4e80143c4e6f1cf84e1e861e4e0e49244d9b9a634d32a56a4d26785e4cfd1bc34cfc58234cfbd6e94ce464ea4cddeb754cce02924ca44bd34c509fc04c4c21254c49e0464bebd9cf4bbcbbbe4ba1f21c4b9c4fca4b34cff64aee9ab54aab7e8a4a9b2e914a90168e49cf233849867f9248ce839a48cc96e74861b829483bd652481050d3477baece477a9d99473afee946f40a9946cf9e7b461ba82645fc50f845f50f2e45f01f8845bb7a8f4595a4fa458aec4f4578efd3455bce6c455007fc452ead494514611144f2b05044cf1bd6449fe062447e66f244430db343ed611a43d9334b43a27ea5439111d2437bd9bc436069b84359c92c42c0da3142a7b18b429554764258fa7e421a09a54216197d4196a6204133dede410fedd3406e5f23401d440f3ff69ab53ff3a2da3f95a1913f5007513f1acd643f059a603ef8186e3ee089c93ed632d63e65f4a13e63d17b3e4865413e37a8373e0a89293e051d9c3dcefd353d4227433cd487fc3ca6a2c23ca192343c8734633c5780523bf3052c3bac7e623bab5e403b4e6de83b365bd53abe2abd3a75ce673a7590503a41181b3a248c5e39f77345399d7f5c396e6e34396d2f6d392a958b38e68b1638c696c738938fd7388c4b4c383a7e3c3836bd283811074737e34b4b37d4a4f237ca2a2837c68926372e18fb3712e60f36abb09d3614b1fe35a7e79735a03a75353fb7c5351fca2734f37fc334deb9e934c823b13478ebbc343d2d6c342019d1341aecad33f71ef633f40508334cbb86333d221732c7d2413278b29a3251e41c323ae53c32241354321be24b31d47e2031b2a9bd319283613190fc7531582aa03075a7242fe326132fd98fd32fa1a9bb2f9340a12f8e05c22f8b9f362f120c252ec3246c2e3a0a942e2c5f7d2e28e4952e26b5ae2dc611f72d847b402d693f482d68467c2d60dee22d32aeac2c4c88822c43a4c12bd44a272b9a4e132b387afd2b035d452ad3c0462ad0020d2a678b072a4510c92a18671729cc0e85295051db291692fe290696b028c56e0b28b8320428a025012882f266282fcade282513e0281f1860281ed45a280fa6ca280e9c2227e116d127b70de527a6c150272d551a26e05ccc26b9ef7226a90f562667e3f3253fb83a2532669e2511dcb324ae0ada24acc8fb24ac64a12426655123de526923a4ab132386f0162338654c232c8da3229850a422936102221f1eb521d1009f21d0b81d21cd75db21b830f6211ed96c21035dd220c5985420ab11f6206a607d20550f332000a03d1ff925731feb0a3b1fe547291f5c28401f522dc31f485e6a1f35b8f31f01c1641eb5c51b1e3bcdae1e2ed3371dd44ce11dd1dc841dc9178a1d6dd5661d6674151d427ebd1d411e421d34e73a1ce49f2f1ccfedb81cc7674f1c860ae01c7cc22b1c1bf2471c0aac611bc754831bb19e4f1b9b28491b1ca56b1acfc7221ab8d7f71a2dcc451a1f419f19f441c2192a800a191870c419168b49190e811618b97236187cce24184d2dec18445b19180570f81800c5d517bee62917985a881749f1061704606016de23ab16d68e7f16c713cf167cc0ec16524d1b161dc6091614614715ef3103155bdb251525128a14a8bb36149b4201144f625b140f08bd13ed592613e42ed013c7e934135ae366132300fa12c9d54612b82a8612ac06b312a6578b128e358b123e7c3b1224f5e51209199911fe165c11b0458111ac2d75113c41d71137ebef10fb4dd510ef8a0810acbbaa1046d51410411e49102d5cb91004cff50fa54dc40f96d8fb0f8b79360f7b97d90f5a22390f4719240f2e69910f2551300f1d05a50e4f411e0e11039d0dc592350d84953e0d7b43940d6f757f0d5d65870d40b0b50d11c9290d067d540d0636700ccadca80c97a1210c7be2b70c556e2b0c2a440d0beb98f30b9d5c550b47d8180b3e19810b2260020a9da5240a8d9a0e0a6a31e80a52265409d7ca6c09ce64d409672b500965e8f508e47e8f08ba9957086574c6083738e907f1b61c07b3970407a13275076a9a71074e92db073777a90717e99a06a1c9bd06782d66061121f00604bdca0604200a05e7eb2c052ff14c04ecce0304d7cfe404562c2e043fd9220439266a0417825403e8a389038a0b83037f28ab036261c4035fedca0355189202ec202d02e0236f02898923027177d2025ac9a00246e5b101e106140194b48101556d2c00c6c0de
  | 7 => 0xffcc4625ff5b66c8fea900e6fdeb8186fdca7e9efd3fb837fd317fddfd2a950ffc80fa1efbfb7f97fbef2d1afbb69cc1faf1e64afaa4edb5fa8c5bdffa85e603fa36b52cfa1085b6f9289157f8fb8fddf8f33456f8cb3d96f8890bc4f834bc6bf7f00e47f7efca00f7c69ca9f7436494f740db48f73d42eef702cb2af6eac122f6e36b85f6d19773f5dea274f5cd0f0bf53a191ff527cd94f5071b44f4e7d953f4d4316ff485faf7f4655c9ef391332ff34f163df32d9b5ff32c2039f32c0fd5f2dfdd9df2724fe6f1936aedf152e170f119e68af1049f23f0e5f333f0b26d13effcb048efebe829efc8bbfbefab0241ef863140ef3855eeeef74d6beeb5df53ee9f359bee90b44aee45e8e3ed4f4d89ed11bb0eecd8d3a7ec9a2513ec5ad602ec023a44ec018d8bebe37975ebba4c1eeb73f732eb71bff5eb5f5032eb48a262eac546e8eac29275eaa6bb1eea89438cea78f865ea6f60b2ea681937ea45748aea3f334fea399d64ea32d61fea316588e9fc1996e9d641dfe9a7542fe881985de8713adde8281645e7fb37a0e7e345d4e7e039e1e7ca17a6e771dc4be76379b4e7534255e72776a7e722904fe6d275f5e5e89da6e5a70720e4a5aff7e491c246e478d8cae436089fe3e35dc0e3bcb04ee2d6cacfe2c5cb2de29d2379e1fd9634e1e0fafde16cc3bfe16cb31ee1634174e1293ceae115fb95e0ecce3ee08f633ce0758780e021ae47dff7c908df74c89cdf4b2e21df137cffdf08301aded4c717ded2d5e8dec48f30de8568dade6d28e1de346f61de25b0bcddd37b9edda95396dda5ff23dd738a5cdd6d967add67526bdd5871a8dcf0252ddcdf991cdcb8a028dca55f85dc6dcccbdc64ea52dc0f400adbd3e956db6ee456db658bc0daeb893eda8d915ada883a06da8014feda4f4f93da3a9a32da299bdbd9714ddbd86c883fd8123375d7f67ff6d7d1e963d7ab230fd79e94a1d6f5829bd6b99e50d69814f1d690d2eed61f75f5d61310d8d5cb0f6cd59c43ffd591a40fd4bb7f9dd45f97d6d360cb27d2d947a8d2d53588d2bc2436d2b8c2b8d27426c8d209a475d202caf3d1fa9775d1e8c603d19d7997d1976c72d16739d1d15b01e0d158fb99d146d5fcd13b68cdd121dcb4d1100d34d1066b76d1018a70d0f2b0aed0d590cdd0ac4f9dd0980de0d051a8bacff5e2e5cf924d4ecf6809becf540617cf2498cace1cc8d7cdf5c1e8cdc154a4cd9f0a5fcd78b89ecd764d66cd47718accf06061cce73bb0cc8196d6cc80a339cc388fcecc286223cc15319dcbd68650cbc3550ecba2b674cb4d0047cb4140a3cad7b247cac541e8ca97bb42ca6eb8c3ca5cdbc6ca518ff1ca250e8ac9f718fbc9a6175ac9185426c8e71947c8e3d5efc8d0ed06c8865796c876ce44c853474bc84a0fd7c8021fc6c7fafa3dc7d742c9c75cbf97c71dfe9cc70aa1f7c6e09106c6a290e1c699bbf1c68d8400c68d497ac62b3828c60d52a5c5ded1bdc5d9cecac493bf17c43e89aac4250716c3ccbe92c2d7f7e0c29eed92c290044cc28bb504c27b03e9c275560cc222cf6ac206cbb6c1bb0a71c1aa3234c15ed92ec0fa6a4cc0daeb25bffc60dfbff0c38ebf833d4dbf5eec36beff0122beeb9032beb1828bbe18bdffbdb0c09cbd91f074bd85c96bbd02c611bcb020febbc09afbbb613426bb0d26e6ba9173e8ba57ceb6ba018321ba01021ab9cd7e3fb99f3eccb97af793b9455aa5b93a5963b939b0bbb8eccbe8b86720a2b839b9c5b80c6473b7cbcb6cb67fe37eb630bb1db6146f3eb60d6d45b5047befb4f2cc77b4852d72b4658e16b42db9acb3ede03fb3c8fe97b393ee19b37e96e5b36cb82eb35c25f5b34b401fb3197d85b2f2f200b2e3bf39b2b43105b28797d6b2651830b1a76b18b1859fe9b1411890b0cf11d9afef1d5eafb6d19daf920a7caf33843aaf00005faef38156ae2963e3ae0b8875adf53296ad83713dad33cd66ad2e08d8ace07b5dacdb303caca0c5c6ac870aeeac4a5fadac2d693aac20bf48abf8253aab26a78eaadd0403aa7392f3aa4bc685aa402033aa207c1eaa081eb3a9ec78e7a9b12317a84d3cb0a8372808a810598aa7f95aaaa7da57b9a771705aa7500914a722bf63a718f57ba6ebc596a6b82209a6a29559a68a34c7a605f2b6a601b94fa5f77ddea5bf2808a5980541a577967ca4cf9e4da48d5b3ea48a53a3a3eea555a3e52b1ca327b4b6a2d4836ba2ab5614a2608af8a212fd7da1f219c3a1dbcb4aa1c13a25a1b85824a1b650dea19ddbf4a15feb5aa0cedfb1a0c9eafaa0a9e669a07aba639feed0489fb85f4b9fa615139f991a869f6118d29f3aa0d39f1a57039e78a8089e2971869e1dae8e9e0b9ba49dc1f7309da4d28c9d9f8c3f9d977bb99d6551dc9d58f7039bd09c4d9b890f299b7a31579b44b14f9af346769a92a67f9a8de2d49833cd9697a0781e978f760d978e57a396ca99ae96bcb806960161d195d6529c95b79ae195ad3c839595dd619566382b94d9b4e594c036d294743a89944cd92393c6935f939051f29355f4489354c8479326091c92e02feb92ddded092d754ac92cc792692c4f34c9296b8b592767e95925695b6923b379991eee6a691846f429145d27e91155fdf910aed6e90f5fe6690d0dd5b90a8022f8f63ff3f8f5d92358f5d58d78ebdffde8e6ab5d48e41887d8df972708d81dce48d4c83478cd825328c24cd838bdc3b778bb6b36d8b7130278a9d9af58a76765d8a211bc78a0dd7c989898cd688e10e8e88874a6788769ff488708e58885843c7884c0bd6879d599387022fe986dfa4ad869e31f28690713f86849692855f88c1853f7bf484db7b138419780b8402886983cb824883a4b3ca83a0226d838db4ea836fddc9836eb1f98364cefe8351084c8256168f81ed21e5815c8c5a813a8359812c5f81811a582380be63fe80abc4598065ae5a7fb2f9f47f79855c7f6642037f6499b57f48a0a07f4451417eec26b17ebc0ef67e5b25b57decc81f7dd5e7077d9e6ea97d7d3c4b7d6745b07d290fdf7c9e53897c7b24137c36a2d47c2b3fb07c0bd0b67bc342ae7bac4bc77b8a63a67af3c49e7aa3ab5b7a709f997a1241ce79d52b7f796ffd447933e67f7921919879180f4d78ba3f8c78838a6c7855d78a782fed40781139c677cbf51b77bf31bd7798633f778398677781645f7762616e771fa40576e1e438767d131b7668ee8f762ef26475e44a9f75df5c0c75c644af756a4dfb75200ef67509c7f5749d33fd743738677401525f73ee763073e23e3f73d1bf7773bafe6e737a5d0f736d34d1733a28a173338bfc73259faf72d66d0072afbe6b72827c3772209f3871ee593b714fc663714bf5217111b98070f20c1070db4b1d70be88357086219070549112700d97dc6ffd17b36f5e53886f53fb656f4999096f24ac326f17b4db6ef5a7e76e9310416e86ad996e83a1b66dcf91d96d6d75d66d2795f46cf1b3dd6ccf2f096ccae55f6cb3e67f6c94e38e6c4686376bf97d276bd81f816bd510526ada83aa6a94ff436a90148c6a52911669ffbf1c6952605d69469f37690b862268aeb373689fb6f16892011a6876a9df6855237d67ff28ec67e2408b67ba803c67a8e1356778c89f677095b767177fc2670db689670cb73e66b6e13b66b69657669c9f0c66999bb16695410b666a99be665bcd46665b4d47660c6e42653fa49664fe7c8564e63c8c6448408764300e74641f12ce64102fe6640afa3463d1855363bbbb4463622784631e733063185ba762e9e78262dbf9ff62b63b2b6280a4b4625a181461df9a2f61d770dd61c3414e616c692161649ce960f928a960d3d63460a97ca9609ffa5e606fd55360659827604b35c16019d2375fd34d4e5ebfeb425e63a3db5dea70cf5dd8d52d5db1006a5d3194005cc4fbab5c883e795c54ba9e5bad5dd85b9529c65b64452c5afa9c435ae819425ac007225a7226b65a33545a59f8811f59b64cc859a89aa15995e17e597ac2a7592fffe058fb7e7a58f51b7958bd6a1f589a69595886926d5882b820584addc758063c9357fea9a957cafd1457bfe9a757985e3f576bc459571e1e745714f74356f5c36e56b0f976567711875663b5b2560b60f955b9cd9c558ffd175572dc845516e7a854d14af75495dc82548c8498546384c8540cdc4853fee66153cbe65253c4478053943545535d7f6d52fda99f5277e59552695fd4521ff9555202222951de204451bdd3c6514468935134f61e5096c74c507c6ef55045beba503a6ba950203ee54fb545374f9aec254f67b7bc4f5dd5d64f4f58ae4f10620d4eb4a5994e7b33714e16d6774d312bc94cfacf524cb119944c8f5b124c8e4bfe4c5659a44c095e174bbeac894b3d7a5c4b34cff64ae855a54aa4dbbc4a45d23d4a2f10b549df70fb49bbf924499606e849214fca491bf3f8485e4730481050d347f1e1f047b7f6f54780f446476e102c4710a26446a67c2346695cb1461c0383461ba82645fd578345f518ad45c339c0457008ae453aea4d44a5c04c444b4d02441bba9844032b6843fb377943d9334b43bf421c439cd330438c98d843561c104301f6c242935bb04257d9604230649f422234b1421cd54a421a09a5420a85ec41e39bb441a19362414920bc4131060d411a38a840f12ea940e3abf140a4eaf6407a96cc4044ef7b402c0eeb401d440f3fbe6e503fa48a263f9eb17e3f9811b83edc051a3e1aab713ddd9cbe3d432a933cea79153ca5ec3f3ca256ff3c3dd6e93bfc42663be3f79e3b9518993b4e6de83b47f8a93b1290d63af65f5b3a99e7e13a42124239e688dd398df3a139209de538de2bdb38b12008389c8f8e386517f7383d729c3836bd283813b6223801a62a37f6e3bb37c6892637c1bc2937bc7819376b07a2373d080c3710c0bc36c3354f365749093657106635f4a3b435dc04a635abc65a35a7e797359e9df5355a40fe34bd6b87346e46413411e0eb340e873a33f71ef633f6aca733ace1113398399b32f82186320b6bc7318dc8a7311295b530dd654b3031865e2eb03bb32eac3f5a2e896d352e726e552e536b642e44b2002e3a0a942df959352de414e32dbc86932da59c422d8464122d4813062c316c002c1118ec2c10c9352ba295bb2b48b1f82ab011662a5e3ec72a152eef29b45e2d29a0c861296aeb4829487a3329268dfa28cabbbb287028e627b70de52691fcb226394e7825ff1b3c25d844ab25b201f8257f11942564087e2532669e251f929924ae0ada24745e442446cc71243b0adb24189fea23c70c8d235469ba233681a223063ec222fc7fcb22b64eee21fdb6f121b830f6216065992144e78c212bfdd12102c76a20bd7a4d207f8c8a200478aa1fd97f411f3299271f3184121f22f5da1efd50a51e1a07ee1dea8bb51d714d821d6674151d39261f1cda897f1c860ae01c7806311c5b6fc51c5657bb1c3945361c32426e1c30ae8c1ba4527d1b3d3d381b394a7d1b319d5c1b2460971ae757021a573dc81a466e1c1a1f9f9e1a09659d1a08a0be19e99dcd1961dda21957257519168b4918b44b4418ad386217a74b5517a2b3fc17909ca61786dc901732716a16411f711635db521617e00115fef46815fb0a7415f471301592b74b1536faca152b5b35151c8add14a8bb36143d8f6b143c431413d0803912fe7eb412554f221240816a11eba34911e29eba10eb3f7a10d7183f10994bf610940700107c60fd106bb5a6104703b910443a99102cf4ab0ff57cdb0faed2530f96d8fb0f7b97d90f1d05a50eefb39f0eac65b10dbf677f0d4f9f720cebaad50cdce0a20ccb91a20c9f82920c541f090c4bdfa60bdd82100b844c1b0b548ebe0ade9c5e0aca90350a8d9a0e0a5d8d35099875ff0914183a09124d2f08e47e8f08cf2a3a085ecbc3084a421107e1059c07c6e0f50789afdf0723c6310708c93e06e33a0f06cf7ce605dd354305ae1f2f05a26b3f059f9806059e37c6057cad69055f76cb052505be04d80b1704d6f2f804c8a591048364ba044a7dad04278f8a04078ad003e8a38903ca4b5a03a2238a030a0ad402f92c7202bb2cce02afb67f02898923027a1af80217e7dc01df302101d2f830012445ed01136bd400b6ce3b00b3ecd900a4dbce004ce80c00307d72
  | 8 => 0xf8cb3d96f152e170ee90b44aea78f865ea45748ae478d8cae1fd9634de6d28e1dda5ff23dd5871a8dca55f85daeb893eda8014fed86c883fd146d5fcd0f2b0aecf924d4ece1cc8d7cd9f0a5fc3ccbe92ba018321b3c8fe97b2651830adf53296a8372808a810598aa7f95aaaa7da57b9a5980541a3e52b1ca327b4b69d9f8c3f95b79ae194c036d2939051f2923b37998f5d92358bdc3b7788769ff484db7b138256168f7d290fdf7c36a2d47af3c49e782fed4072827c376f53fb6564e63c8c64102fe660a97ca956771187507c6ef540e3abf140a4eaf63bfc426636c3354f257f119423c70c8d1c5b6fc51c32426e1b3d3d380cdce0a20c4bdfa60bdd821008e47e8f0708c93e01df302101d2f830012445ed
  | 9 => 0x8e47e8f
  | _ => 0
def PT_I : ℕ → ℕ
  | 4 => 0x2b2240000b224100000024200007d25100007025100002325000001c25100002424300002b22500002e2240000162510000492510000b923000003222100006423200000d23000002c20400007124000005f241
  | 5 => 0x5a2120000943300000b423200029f26100048c20500013f2400001cc232000058a410000d92210000b222500014324000002f22600034c32000011a2430001c721400045236000034b3410004202310003fa2040002652400001d4b510000e82420000cc2150000323040002812300000e22410001652240000dd2410002352600000bd2210003602050000c82300002c820400002ca120000c23010000a72320004722050001a82140002043600002cb32100029632000035620500023723200002cb3200024730200009524100014c2400001e62300000bd20600010c23200010020400012b21300001e2130000772400002d431400017320600009822300039b2610001f42430000c43040001f223100004d23100022e3400003b42160001f122600003b2430003b620500005e20300017033100038620400005a21300001f24100013b2040002442420001c72160000f83140000162210000cc21400000d2500003b52400001e93020001d02040000f4a4200023134100016b2310000022130004282050000523310001732040000f47400004272250000ef3200001a62250004c93200001323500003212050001d02240003112160003112130003b13320003a922600000632000019a2010000e726200039e20600004220300029e23100012b21600008735000011ba210000c93210002442310001c32200000e223100009a2040000eb23200047021400001924000039e20500041022500038620600012f2030003f13400001d47300001a821500002cb020000032200002b72040000f4b0300002ca4200029c2150003162600000bb2600000a021200010e6300001d323100012c2210001133300003fd24000031b2400001d02030000782430000fb23100006f2430000f33200002722060004793310002f32200000082610002dc2600003a923000001b2120000352210003272040003613300001d620400003720600029e23000027925000008e33100001321300000a2320001b920200020421400045d3400000db31400032720500009920500027f2320001813600001c221500001b3310004642040001bb21400038620300010020500000520400008821300050734000003033100034125100009c23200033124100000d2410002792210002103210002583130004ac23200030f2300000c23020000952210000052060001703020004d63400000de21500020b3030000992030001d620600047c24000025e22100048c20400049234000013234000001d2250004432010003272030002a83300002bd24100002424200016b2510001682320004fd2400003f13210000a821000026321200011b0000002b72060000952010001f734000022b22100005e2120000cc21600038524000000d2300000bd20400015823100002b2020001352410003dc2050001783300000f62230002b72050001d0205000232231000333332000446231000126a410000aa0000000f4b0200020d2410001ae34100019723100006f2250000063430000b42510001c221400027d2050001792120003922310000df2160005262200000f4a120001d325100012520400000520300036a2300000bb2210002302010004bd2300002b92400002d721400011a22300014121600012d3400000752130001e13210001252050004fe23000034d23000019524000019424100001522500002c0000002bc2140000992060000aaa510000fe22500002c7400000e2235
  | 6 => 0xba30300014732100001e223000016312000262360000222a40000091a600001352150002232050002722210001192210001c9b010002bc3300001f52250000252320002a422100022cb02000102a1300043ba4000002432100002d340000041a6100025db6300001d21300001e2030000b232100020b20300001a2140000142320000133600002a3a600001413500000b031300004b2030000d4a630000bf2210001a22040000c227000040b3040000fd250000030304000039301000115205000081a2300012a21400035c207000377b3000035620400000522700006232100018c2050001633020000b020300012721200009da210000a7a400001ea2030001bc30400016822100025331200004d240000041a52000443a04000081a0300038a3030001d9a6000029320500021d606000118212000326a61000049226000042a0300010fb20000057b3000023db630000bda6300006120200023ab5300018c2060001782020002ea2040003da6020000533210003b720600021e3010000e72100002a424100009b21200032d340000412b30000081a2100001e20700000d23200019c3050000d0230000091a2000018233000038f2070000ca23000037934000001920400005d3700000b7314000398b500002423400002763020001092030000642200000932070000233100000c7206000081b4300000ba300003e67300000c632100033130400007eb130000f8304000277a40000084207000025217000126201000005226000064221000041b3100023aa0300000f20600001d2260000ce2200000b133200009320400010fa40000012a600000f0351000014216000177b61000078230000222b2000004022100006723000020130100034f20600017821200014a2040002953400001a730100013723200003c212000212240000161a40000031a130001a021000006c22100025b330000272b030002182400002ac20400006824100000320100004e21600041f26000018fa420002726210003f6b400000242030001a62200000f2a4000001633000004f2160000612120000c521400010c22100012121300032b27000035723200021b20700021d20600007ea23000073203000382a400000c520400004110100016b2070000e53600001522120000862050000f2b50000043b13000019231000035226000177a230000d73120002a02150002aab0300023f20300004922000018533200004e21000001c3210000cc31200007220400028e205000139b300001e731200000822100015c3520002a234000035c20600014130400008a24000006e2210001bd30100014e332000031b430000862410000ea21500014435000027ef500000f621300001c3100001132120003cb3320000533300000892040000ad20200021730400012a3130001ce32000013a22400022c6240004392400001d9a3000012b207000091a30000233614000323a40000408340000138331000105312000043a2300002d360000004226000326b030001013210002336150000d73020002a72040002823210000d32030002d62040002ab23000017132000023da0300024a34000021e3320001413210002a423000018c2070001bb23200012c35200010a303000031a63000400a6000002521000027ef2000015d33000000c21300006e2050000f622400032c20600004262100000020200021da050003333040002c92040000b62150000c42430001d96200000c72050000542100000142100002a422000007121200035c20400009521000019230400032e7120000492500001b921700004623000013320300003632100014b3400000943300003562060003f12500001a22070001b4a600003c033000020e2310000703200000292320003793700000fd3430000ee2210001dc22500025120300009320500042ba50000102a320000352500000a120400001e2210001d96210002f82200001b921500032d35000037f220000031a030000f936200018a20300013c20400026d3210003642600000b733200009da400001dd31300021b2040000c92060003e6b30000139a400001933210003617030000c42210001232060000262410000f2a200000a024300017924300036f30400009020400027ee2000001c24100008721200009523200009b20200032537000016b20600018c20400001c2030001112040001883700000c0321000233a400000f03320001a32150000392130003db20400003b3210000292160001e322600035036000032eb5000001022400010832000009020700000bb4000038e2400001962050000cda5300001e2050002342060001d3304000028332000102a140001232050001433430000a022500032926000019e33100014a20700021320500008620400038420300017234300025da060000cdb020001fa20500014024300005222000009521400017e3300002132070002fe204000398b300001ad3130000bda430003d034000001f3500000902050001be3210001c2b3000025da0500008d2060000bb3210003cb35000023f21200004f2320000d6321000205204000382a6000006a3300000ff3210000053300001222050000d133200013e30400009f6210000c42200003733020001a6226000069a300003172140000e0a1400027ef510000a7a600000a7a3000032b2120001d020400027ee420002173120000e830400010c21300030627000016c3430003ee20400021832100009fa5300010e3430002043700000fb23200018833000038f2050002c830300000732100010b33200007d22700010d243000177b030000bdb030002f720400006d32100035865000013b33100002030300018921600042620400008f203000323a6000020436000022d21000007d2250000d4b5300023730400008162100009f7100003e6b500001ea36000004d21200011621000027e4050001c9b510002132040000bc360000358a4200017a3040000cdb6300017522700021b20600027e10100026e6600000c332000007f3700000e4b51000406203000081a5300023371600003e23200044020300012033200038722000007ea430000ae30400003c2040000052250001b921600010a3120001aa2020001fa2040003e332000012e6240003913500000dc3130003793600004262050000bdb5300012ea030003e67600000f721000021ca300003662310000b933200002d37000008d2050001443210001083430002337120000492270004143700001552040001f830100037935000027aa6000018d21600020434000005621400009b20400040b3600000f2a3000000ba6000005d33000014e3400001243300000492210001ee3010001617030000bc23200033f3120001e8a060001e32250002ed2030002e13400002953700001cab030001703130002c02700002543120003a03040003023400000e4b6100031da520002ea20700025da0300013521600019a22000009fb6300035030400027ee430002442040003122040000f2b510002623040001c91010003a320400040835000025da0400027ee3100015a312000043a43000042a5300003f2070000a823100033db130001e8a0300021ca400001b73200002232040000e0a1200034d2320000ea21600001d2270003e120400003d30300041633000005820400015ea1400004121000000930100000820300001421700019120500039520400012320700007320500022ca03000413b03000041a3100005621000016820400001d2240000b83010000972120000e530400009020600009c21200029031200030622100005c27000000c3320001b4b4000013d31400019120300007eb6300029420400021d6030000ed3200003ac3300002f72130000153300003152210000d3205000041b610001c9a51000443a030003d22030001c9a210001ca66000033da230000333200003113500000e622100000935100008e3600000193010000ec22100027ee5000001f36000030520600012c3200001e233200010c2030001352140000b62160002f9330000400a3000000e2100002a632000002d33000011b31300008620700022321400038b330000394a500003193040002a3a5100027ef3000017522500014d2600001fca1200000322100007323100024a37000035c205000219213000047330000252a210000de2030002cb2060000f2a3100005432100027e50400013e370000012a4000018d21400032c20500008e23000006f2200002ec22100028f22100005c223000042b1300005623200021da0400003c2020003aa30400005332000040e7030001462140002d922300042f3600000a02200000ad33000003f2050001f92200000522430002fe212000213206000220a600002a120300036db030002aa6240001ff23100026f22100001920300012ea61000102a120000ff304000069b40000035220000031b530002f335000000d2710003222030000d633000018836000033da0300014922000027ef310002aaa1300006120400001a20400021b20500022ca6200001270100040d33200018e30400031730400002732000008030200027ea410003d922400027e40200012c24000007eb610001dc2140001853140003093200003b5b30000277b500000f2b4100004f2170000cda030003cf20400016b20500027ef430001c9b6100003f2040000be33000017922000007f3040003062400000022100001713300003ca22500021822000010422000000134000000522000001a2310003d63300002a72070000022230003eb3520001e8a0400008823200004f214000017301000015223000043b010000fd2300002a422600021834300041430400004161000042d350000212260000068321000259a0300000f20400028f2200003f23300001b4a300003803200001bf22600004170200015c31300001023100004161400008a22100014e3710003c834300023b221000252a03000412b5000006723100006c2030002342040003052030000f2a210000f83600000172070000f030100003e21000006021200004161200042d33000000d21000006e20600027e5030003b420300020520600042d3400000e53050002de2120003543040001172030000e11010003132040000f32100001383720001462320003752040002863500000e537000025f2320003b72070001e421200027ee530001123300003d0740000387225000283207000084204000259a5300007ea4100011423200025020400008d20400028033000016e3040002a72050000c7207000252a2300017421300027e10000020520500012b212000041a300002a72060000ba20400018722600000c34300001a20700021da5100012c34300021ca6100008031200009fa030001452030002cb207000125b5000015d2140000f522100025631200014d3030000bc3040002fd33000007d22600040fa3000000522100012121200012b20400014a2060001c9a410002163020000e4b3100018722000022830400027ef2100030235000014b3300002cb2040000912300000fd3720001a826000001532100027ef420000ea2140001642040000ef20600041c21700032c2040001e32270002c320300009a2210001a22610001fca310000b7301000293206000259b4300021da0300027e1020000f03140001b3a400003d7b5200000f207000196204000043a410000333210001cab4100040b35000011c33000012d203000252b130001502260000292170003452270000f93430003e2b420003e12130002f332100037933000010fa300000af3010000c12020000832210000e0a1500015e0000000ea23200000c33000001e20600034835000004533200034522500026f20400007430200003d3400003d0b4000021222100027ee40000049225000047360000139b500000683030002e231200023ab130003b720500000f2050004413200001fca320000ce3720001c9a5200017c2120000ad31200022723100011d2120000e4a310003aa3130001fe24300027ee51000259a230001633120001a622700016d21200005f340000361a6100018fb0200004f2150000b621400011121400004b22100016425000039fb5200000c320000252a630001672130000c133000004f21000012a204000091b4000007ea2100012320400014b22300016c3200001452120001962070000916300002123230000ba2100001212040000252160000133300000f73040000b623200004d20200006e20400001d225000196206000029214000069a6000012ea5200023aa2300032820300038f2060001642030003d6340000395270000042a210001caa530000142150001c9a310003b72040000063210002b52030002932040001ed22100003320400000231300017b3040000a82040000503210001752210000653010000a22030002ea2060001d33140001d53040001b3b300000a122100008421200005e2210001e8b320003a32050003be221000177a5100012eb0200023b23000022730400035e33000012b21300027e5000002f822500024124000029a21500014322000031f3200001a82210001c9b3100002e33000019322400027ef400001a22320001a92030001222140000f200000020433000021d2040002d9303000394a400003e0b030002b73030001912040002932070001fe2200000642430002a23300001c63130001d92210002d93040001d624300028f22500003e3120001d822000035ab400000932060000b72340000e00000002cb2050002a3a30000382a300003e63300000d400000037b2170004323040002e6362000312207000043b030001e8a620000fd220000029215000087207000177a4300001a2030001776500002337030003ad37000004e23200021124000021023000020e25000008720600004171200019c3130001b3b6000001e2040003c42040000422210002b722300037b21500020324000009e21200015ea420004272400001692040001803130002727500000602020002df3040003236250001f92500001caa2300040b3700001c9a610002ea20500003524300017232000002521400015ea150000ef2210000862060002052070004212700003122050003d0b300002e322000007f3050002de20300037762300001421400030520500032c207000057b500000f26300001a5203000041a6000017131200021da0600001f330000277b3000027ee30000177b130001db24000003633000028d205000233a500000f93200000d62230003db205000168206000097204000033210000041b4000005c203000404b400001152030003dd3020000ba3130000ba21400015eb320000b62170001a220500028e2040000042130002b43300000e4a6100003f2060000f2a6100000bb1000038f2040003d12030000f22300001ec22100021d6040001d221600040fa600000e461200018835000042c34000027aa4000007f3600000972070001bb2140001af2300000e4a52000091a210000c72040000127030000417140000c52320003432040000810000000fd321000177a6300013d30400024830200005f33000017522000007e00000019e24000015ea1200032420400020f204000005243000161a6000008d2210000bb23100000933200035ab3000043ba600002803200001d535000036f3050000690000000d4b0300015ea62000073204000312206000223231000012a5000013c22100005222600012eb430000b022100018f6150003d220400043920300008720400034e2270004262060001872500000872310002e13500000a821200037a2040000570000000872050000e410100013630300014022000009222100012b20500007d2430001222040003103200001732400002d423200009db410000cd62400007b2120002423300000392060000f731400021d2030001bc3600000d4a4300002d35000002f33000025da5300010135000014a2050000c830200018921500003833000027f3310000430000000cda130000420000000192140003f1203000096203000177a0100004100000011323100023521200029732100031b21200000e21400009c20300008a23000032b20400017e3020003152040000c233000012ea63000041a510000263210002d83300000632700002a831300032534000009da6000013d32100038924000013523200001630200008d2070000812210002e63120000bda130001843300001f83320000003100001cd330000188340000091a5100042ba400003452210000a4302000041b5100004924300023aa430001b923200012b20600013b240000426207000360b0300004c20400016b20400014022100029123200015b2130001d020600020435000024620300006e20700001200000019c3030000cdb430001a32140004232040000bc31400028d20400005c22100000b00000012c2500001d9b4000028c3120002be3040001e62250000eb203000033214
  | 7 => 0x1835000000ba13000018a53000019f64000008a01000005b30000010605000003321000020b4000000d10300003b703000012b30000016627000034a0700000e621000019f52000030b50000029605000016321000017a13000016616000004505000044a60000005a4000003930300000aa52000009a51000044a50000030b30000002707000018b60000019403000003704000008a31000039704000016a5300003cb5000000e60600000cb13000034a0400000d701000011100000019e5300002cb6000000bb4300002fa5000001e10000000b60400001320400001b203000007625000004f41000021303000019a3000001677000002262100001aa40000014106000029a21000026a60000002a21000019f53000040606000037a30000029603000003b20000019e5200002f32000003ba5000000810200000da60000022624000006b70000000b3000000ab32000009b3100000762400002b202000015610000001b6000002b312000017100000018100000014a31000004f54000037f5000000d704000004f60000018b1300000ca2300002a70300001f603000001b70000016203000009a7000000ba73000007a63000020612000018b70000043260000006a41000021321000005a5300003a60300000b705000015321000013a13000035a6000001b221000012a7000002da30000017b63000004a3000002cb4000002bb40000003203000003b2100000ca04000003a23000004e24000003a03000013a7200002c720000016b6300002220600000aa02000009a71000013704000008103000020e50000008a61000007a61000022714000020f5000004160500001672100002cb30000036100000015b40000000b10000037f60000044a7000000e20300002bb70000004e21000002a5300001e604000001a51000004504000012a12000003a70000000a41000004f20000043a40000007b43000002221000006b21000036b60000005b13000004e6400001670400003aa6000000410200000260600001a321000021a41000007703000004b1000003560300000910000001ab61000017203000044a40000011a41000003705000032b50000003b43000014b5100001860300003ff40000027704000032f2000002ca2000003f50500002fa6000003b60300003ff20000022a05000013b53000017a70000015b5000001a10000003ba4000001a30300001e603000007a73000002b43000001b31000017703000004e40000034a0500002db40000010100000006a71000022203000004f31000003b70000000b21000005a73000043660000022a21000004f5300001760600003a100000010207000004103000023710000002607000004a60000039703000021b2100001c70600000c62100003ff4200001062100000f106000019a4000001020400000da3000002fa40000003a73000002704000017614000013203000000b60000005321000035a0300001770600000670200004160400003ff10000039b0300000260500001760400000e703000022a71000020f20000012b5200004010000003750500003b702000000a3000001b603000009706000010a5300000fa3100000e706000019e60000021703000002a23000001a71000011a4000000c20400003ff54000000a71000030b7100002050000002da4000001aa41000004e6100002fb2000000d106000043a70000011b0100001b60400000ea53000006a70000037a60000005a70000019f02000007b6000002b602000037f41000007100000006705000022204000016603000017b5000001a313000044b7000003740300001562300003ea5300003250600000732100001572100003cb60000005b60000034604000031b70000043a50000004e30000037f5400002db7100001670500000270500000360300003ca43000010a0500003ba52000027670000030b41000029a03000006701000039a63000040605000038a31000032f52000012b70000006b40000037100000032e50000037e2000001272000000450300001ab40000012a6000000fa0100000e60300003240400002ca60000010b7300003cb70000019101000033710000004f3000003fe40000037e2400000c60700002fa2000001670300003f100000031100000032f65000026b21000011b4000001a72500000eb13000004f10000018a71000015a70000037e21000037504000030a51000005a50000035a2300000c60600002db31000026b6000000ca43000034a13000001321000037e6400001aa7100000ba5300001b70400003710200001ba0400002f21200002e221000004506000004501000004e65000004f2100001a70300004060700001b70600000810600003eb70000032e35000011221000022603000019e5000003210000002cb5000002e604000004404000011b50000015a5000000260400000ba71000012a50000004f34000004e6000000aa42000009a41000032e32000032505000021100000044a30000011a50000044b20000008a21000006a40000026b4100002da51000013603000037f30000035b13000034206000033103000032e15000027b60000031a53000032103000034b4300003c303000013100000044b50000010a03000015b70000033b21000001b20000035a70000013a6000000ca0500000f105000026321000019e0200002e60300003fe60000009704000013b6000002f72000001fa0300002da7000000cb63000003b6000001ab50000026a6100000bb63000000b20000032f4200003061000002760500003fe3000000410600001a713000032f64000037e30000004f24000007a53000031b13000037220000044b60000041a70000032104000018303000006a31000039b70000002203000005a43000004e3100000d10500002ea7000001f20600002260700001c716000016706000018321000003625000001b40000004a2000002fa12000012b5000000ab62000009b6100002ea21000003a13000008b41000029a4000001aa70000004f6300002ba70000002a0300002ba0200001637000003a60500002d10000002da41000039350000031a23000004f51000009606000002a13000001a41000000a3100003520400000510000000e60500001aa7200003460500001c703000030100000002601000032e40000001b3000002ca5200002ba4200002fb4000002aa63000005b50000029a4300001b10000002fb32000004e5200002db4100003e704000010205000028a5200000cb6100000c205000041606000001721000013604000027a23000030b60000005b70000019a60000020505000007b13000026a51000006b51000005b2300002e62100002220700002db0100002a707000004f52000043a6000001ab60000004e51000011621000006605000018b5000003b202000026100000004b4000001ba21000021b03000019702000031303000002706000025a52000003721000003b5300001aa5100002fa72000003703000004e3400000e707000020f4200002cb3200002bb1200003eb5000002ab43000029b13000026b5100002b705000018b21000008105000018704000022606000026b4000000c706000022100000028b3200002040300002172100002970300003c703000002b63000001b61000029221000000a40000017b70000027b4300003cb03000000b51000001100000010716000026b31000004e6200001b605000032e3000000ea21000024a42000026721000020f54000032f50000015b7100002ba40000023a4100000b321000017a71000013715000004e63000000b40000022a5300001875000001ab2100000da2000000960500000d104000021a2300000ca41000025b3200002ca12000020b2000002ba7200002aa23000029a7300000360400000b704000010607000022a06000019505000021b70000041603000028a7200002ca30000029a70000036b4000003930400002d230000027a73000020100000020e1400001870300000260300002661000002720300002cb70000005b2100001fa13000037e6000001a721000007a5000001ba0300002a100000034a0600000270300001950000000c605000023103000012320000010203000024b02000020f30000004e20000023b21000043603000020e1200000410500001ea5300002050400002fb70000019f12000015b21000022b4300003bb5000000960400000ca03000043b03000025a7200001b621000001a70000021b13000029a60000020e6400001221200003f500000004f3200001940400001da42000009b70000031b60000036b3000000361400000360500003bb6000001ca5300000e22100001b606000010a0600000c707000019f51000011b71000022a0300000c10000001fb4300003ff50000039750000012a40000024a7200002ca50000023104000007721000001a4000003750000002c212000026b5000001060400002760400001ba53000015b6000003c350000020f40000022a7300000262100001eb1300001aa53000015a51000005721000020f3200001e606000036b50000021a73000022704000004502000013703000020f5300000b72100003aa40000000a50000039100000011a7000002010300003e30300001db32000019e31000022221000005a41000018a2300000ca21000009603000008104000000a70000006a6000001f60500002a70500001cb43000007b21000026b7000003b60200001fa23000004f40000016a0300002fb3000003ba02000019e3200001170300001950100003170300003fe20000035a04000011b41000020e20000017a5300001ea73000019e6100001bb4300001910300001660400002260400001770400001ab13000010a21000034203000016a13000013a04000020e62000022a0400002ba3000002bb6000001da7200000ba70000008101000006602000022205000044b40000018b4300001ab7000003460700001ca73000027a60000030b7000000010000000c20300002fa3000000c70500001cb5000003cb4000001ab0300000e60700001c100000006a30000002100000044b30000000321000037f20000000b7000003ba70000011a21000019f4200000ea06000015b30000007a7100000c604000012b6000002c320000017b4300001ba73000019f54000017a03000005a7200002bb3000001aa73000004f65000004104000015a4100003250000001910400000c221000020e30000014a41000013605000001b21000016b4300001510000001f607000027603000018a73000007a60000034606000013a23000004f64000012b20000010603000032b20000012a20000039b04000019f60000032f30000020503000019f50000012b4000000ca07000015b41000035605000019e3000002a70400001660600003762000002e60500002da5000003871000001022100002ba6000003bb70000000b50000017a2300000b703000004100000001a5000004110000002da60000019e6200001410300001b20400003c10000001e605000031b03000015b3100000b706000016a23000034207000011a60000020e60000014b2100001f703000012a4200001e705000017626000027a70000013b43000020506000016100000020502000020e65000020f12000044a2000003420400001f60600001662600002260500003eb0300001872100003c75000000ca06000020404000011a5100002fb60000020e40000005730000020f3400003e70300001f604000015a7100001160300001410400000b100000014a61000039b60000005330000032e60000013a70000012b32000019504000006b60000004f61000013a73000010206000030b4000003fb40000011b51000005b40000020f60000020405000004e5300000bb7000003bb40000013a03000012a3000001370500003ff6000003fb2000000970500003e100000043100000019f3000003460300002ea60000011b31000031b5000001ea70000016b70000037f40000019100000007b70000032f40000003a60000027270000040603000007a7000000c207000010a63000002602000001b5000000fa41000004f5000002040200000c603000004101000020106000012a72000007b50000009703000036b70000019506000019502000020f14000019e65000019f32000000721000029100000029203000020e3200000770400001940100002cb2000000ea63000019f40000032e20000021b40000021b60000035100000032f60000027100000019f4100002b702000011a71000040604000031b4000001f20300001fa06000006b30000019e4000001661400001fa5300000f10300003fe50000034a0300000ea03000026b3000001ba70000002716000021b50000010b4300001c70400000e10000000fb21000000a6000001940500000c20600000e206000037a2000001ea4300000c70300002d63000002b60500001cb70000004e5400003ba60000016b21000003100000004500000004e4100000eb4300001da0200001060600000660100003420500000e60400002ca7000002fa7000003410000000031000001ca1300000d102000022a07000007b03000019402000037e40000010a0700000300000002e10000001910600000f10400002fb5000002ca40000019f31000010a23000037e5000000fa6100002a706000039b50000001a6000000bb21000003a61000019e42000010a0400001f10000000730300003eb6000001ba13000010706000035604000027a0300001aa4300003520300001e706000018b0300000200000000100000000000000000ca5300000ea2300003ff30000029621000005a6000003aa70
  | 8 => 0x505000000f41000000403000000f54000000f60000000a30000000e24000000400000000e21000000504000000f20000000e64000000102000000b10000000e40000000f31000000f53000000103000000a60000000e61000000e30000000503000000f30000000f10000000506000000501000000e65000000f21000000404000000f34000000e60000000405000000401000000106000000f24000000e31000000a20000000f63000000f51000000402000000e52000000f52000000e51000000b40000000e34000000e62000000e63000000e20000000105000000f32000000502000000f40000000f65000000104000000f64000000100000000f61000000e53000000406000000f50000000101000000e54000000500000000e41000000000000000e32000000f62000000e50000000e10
  | _ => 0
def Z_I (s : ℕ) := bar 104 (Sgen 104 9 xs_I PT_I) NN_I (idxGen NN_I HT_I) id pool_I s
theorem z_0 : span (Z_I 0) 0 0 = true := rfl
theorem z_1 : span (Z_I 1) 0 0 = true := rfl
theorem z_2 : span (Z_I 2) 0 0 = true := rfl
theorem z_3 : span (Z_I 3) 0 0 = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_4_0 : span (Z_I 4) 19 0 = true := by decide +kernel
theorem z_4 : span (Z_I 4) 19 0 = true := h_4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_0 : span (Z_I 5) 150 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_5_150 : span (Z_I 5) 129 150 = true := by decide +kernel
theorem z_5 : span (Z_I 5) 279 0 = true := (@span_join (Z_I 5) 150 0 129 h_5_0 h_5_150)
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
theorem h_6_1350 : span (Z_I 6) 1 1350 = true := by decide +kernel
theorem z_6 : span (Z_I 6) 1351 0 = true := (@span_join (Z_I 6) 1350 0 1 (@span_join (Z_I 6) 1200 0 150 (@span_join (Z_I 6) 1050 0 150 (@span_join (Z_I 6) 900 0 150 (@span_join (Z_I 6) 750 0 150 (@span_join (Z_I 6) 600 0 150 (@span_join (Z_I 6) 450 0 150 (@span_join (Z_I 6) 300 0 150 (@span_join (Z_I 6) 150 0 150 h_6_0 h_6_150) h_6_300) h_6_450) h_6_600) h_6_750) h_6_900) h_6_1050) h_6_1200) h_6_1350)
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
theorem h_7_1050 : span (Z_I 7) 42 1050 = true := by decide +kernel
theorem z_7 : span (Z_I 7) 1092 0 = true := (@span_join (Z_I 7) 1050 0 42 (@span_join (Z_I 7) 900 0 150 (@span_join (Z_I 7) 750 0 150 (@span_join (Z_I 7) 600 0 150 (@span_join (Z_I 7) 450 0 150 (@span_join (Z_I 7) 300 0 150 (@span_join (Z_I 7) 150 0 150 h_7_0 h_7_150) h_7_300) h_7_450) h_7_600) h_7_750) h_7_900) h_7_1050)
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
theorem base_I : ∀ s : ℕ, HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733174558084677963018715644559360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s := by
  refine prove_base 7 104 9 (fun x : Fin 7 → Bool => (340281733174558084677963018715644559360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) rows_I xs_I pool_I NN_I HT_I PT_I
    ⟨(fun i : Fin 7 => (0 : ℕ).testBit i.val), (fun i : Fin 7 => (38 : ℕ).testBit i.val), by decide⟩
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733174558084677963018715644559360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := Leaf927.base_I

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [9, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [12, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [13, 14], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [15, 10]] 16

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733174558084677963018715644559360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107701__k10

theorem PEqualNP.Outside.V_meta_107701__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733174558084677963018715644559360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281733174558084677963018715644559360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107701__k10.upper, PEqualNP.Outside.V_meta_107701__k10.lower⟩
