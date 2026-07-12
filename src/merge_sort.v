(* begin hide *)
Require Import List.
Import ListNotations.
Require Import Recdef.
Require Import Arith.
Require Import Lia.
Require Import Sorted.
Require Import Permutation.
(* end hide *)

(** Neste trabalho formalizaremos a correção do algoritmo [mergesort]. Esta formalização envolve diversas etapas que incluem a definição de diferentes funções.  *)

(** O algoritmo [merge] a seguir recebe um par de listas ordenadas como argumento. A função [len] abaixo, define o tamanho de um par de listas: *)

Definition len (p:list nat * list nat) := length (fst p) + length (snd p).

Function merge (p: list nat * list nat) {measure len p}:=
  match p with
  | ([], _l_right) => _l_right
  | (_l_left, []) => _l_left
  | (h1::l1, h2::l2) =>
      if h1 <=? h2
      then h1::(merge (l1,h2::l2))
                else h2::(merge (h1::l1,l2))
                end.
Proof.
  - auto.
  - intros. unfold len. simpl. lia.
Qed.

(** A seguir apresentamos algumas definições e lemas que podem ser úteis. Eles podem ser modificados ou removidos de acordo com a sua estratégia de prova. Outros resultados auxiliares podem ser adicionados, se necessário. *)

Definition le_all x l := forall y, In y l -> x <= y.

Lemma le_all_sorted: forall l x, Sorted le l -> le_all x l -> Sorted le (x::l).
Proof.
  intros l x Hs Hle.
  destruct l as [| a l'].
  - repeat constructor.
  - constructor.
    + exact Hs.
    + constructor. apply Hle. left. reflexivity.
Qed.
 
Lemma sorted_le_all: forall l x, Sorted le (x::l) -> le_all x l.
Proof.
  induction l as [| a l' IHl'].
  - intros x _. unfold le_all. intros y Hy. contradiction.
  - intros x Hsorted. unfold le_all. intros y Hy.
    inversion Hsorted as [| ? ? Hsl Hrel]; subst.
    inversion Hrel; subst.
    destruct Hy as [-> | Hin].
    + assumption.
    + apply Nat.le_trans with a.
      * assumption.
      * apply (IHl' a Hsl). assumption.
Qed.

Lemma merge_permuta_pair: forall p, Permutation (fst p ++ snd p) (merge p).
Proof.
  intro p.
  functional induction (merge p).
  - simpl. apply Permutation_refl.
  - rewrite app_nil_r. apply Permutation_refl.
  - simpl. constructor. assumption.
  - simpl. apply Permutation_trans with (h2 :: (h1 :: l1) ++ l2).
    + change (h1 :: l1 ++ h2 :: l2) with ((h1 :: l1) ++ h2 :: l2).
      apply Permutation_sym. apply Permutation_cons_app. apply Permutation_refl.
    + constructor. assumption.
Qed.

Lemma merge_permuta: forall (l1 l2: list nat), Permutation (l1 ++ l2) (merge(l1,l2)).
Proof.
  intros l1 l2. exact (merge_permuta_pair (l1, l2)).
Qed.

(* Auxiliary lemma: le_all is preserved through merge *)
Lemma le_all_merge: forall x l1 l2,
    le_all x l1 -> le_all x l2 -> le_all x (merge (l1, l2)).
Proof.
  intros x l1 l2 H1 H2.
  unfold le_all. intros y Hy.
  assert (Hperm: Permutation (merge (l1, l2)) (l1 ++ l2)).
  { apply Permutation_sym. apply merge_permuta. }
  apply (Permutation_in y) in Hperm; [| exact Hy].
  apply in_app_or in Hperm.
  destruct Hperm; [apply H1 | apply H2]; assumption.
Qed.

Lemma merge_correto_pair: forall p, Sorted le (fst p) -> Sorted le (snd p) -> Sorted le (merge p).
Proof.
  intro p.
  functional induction (merge p); simpl.
  - intros _ Hs2. exact Hs2.
  - intros Hs1 _. exact Hs1.
  - intros Hs1 Hs2.
    apply le_all_sorted.
    + apply IHl; [inversion Hs1; assumption | assumption].
    + apply le_all_merge.
      * apply sorted_le_all in Hs1. unfold le_all in *. intros. apply Hs1. assumption.
      * unfold le_all. intros y Hy. destruct Hy as [-> | Hin].
        -- apply Nat.leb_le. assumption.
        -- apply Nat.le_trans with h2; [apply Nat.leb_le; assumption |].
           apply sorted_le_all in Hs2. apply Hs2. assumption.
  - intros Hs1 Hs2.
    apply le_all_sorted.
    + apply IHl; [assumption | inversion Hs2; assumption].
    + apply le_all_merge.
      * unfold le_all. intros y Hy. destruct Hy as [-> | Hin].
        -- apply Nat.leb_gt in e0. lia.
        -- apply Nat.le_trans with h1; [apply Nat.leb_gt in e0; lia |].
           apply sorted_le_all in Hs1. apply Hs1. assumption.
      * apply sorted_le_all in Hs2. unfold le_all in *. intros. apply Hs2. assumption.
Qed.

Lemma merge_correto: forall l1 l2, Sorted le l1 -> Sorted le l2 -> Sorted le (merge (l1,l2)).
Proof.
  intros l1 l2 Hs1 Hs2. exact (merge_correto_pair (l1, l2) Hs1 Hs2).
Qed.

(** O algoritmo [mergesort] é definido como a seguir: *)

Function mergesort (l: list nat) {measure length l} :=
  match l with
  | [] => []
  | [h] => [h]
  | h1::h2::l' =>
      let l1_half := Nat.div2 (length l) in
      let l1 := firstn l1_half l in
      let l2 := skipn l1_half l in
      merge(mergesort l1 , mergesort l2)
  end.
Proof.
  - intros. rewrite skipn_length. apply Nat.sub_lt. apply Nat.div2_decr. lia. simpl. apply Nat.lt_0_succ.
  - intros. rewrite firstn_length. apply Nat.le_lt_trans with (Nat.div2 (length (h1 :: h2 :: l'))).
    + lia.
    + apply Nat.lt_div2. simpl. lia.
Qed.

(** A correção do algoritmo [mergesort] é obtida com a prova do teorema abaixo: *)

Lemma mergesort_sorted: forall l, Sorted le (mergesort l).
Proof.
  intro l. functional induction (mergesort l).
  - constructor.
  - repeat constructor.
  - apply merge_correto; assumption.
Qed.

Lemma mergesort_perm: forall l, Permutation l (mergesort l).
Proof.
  intro l. functional induction (mergesort l).
  - apply Permutation_refl.
  - apply Permutation_refl.
  - apply Permutation_trans with
      (firstn (Nat.div2 (length (h1 :: h2 :: l'))) (h1 :: h2 :: l') ++
       skipn (Nat.div2 (length (h1 :: h2 :: l'))) (h1 :: h2 :: l')).
    + rewrite firstn_skipn. apply Permutation_refl.
    + apply Permutation_trans with
        (mergesort (firstn (Nat.div2 (length (h1 :: h2 :: l'))) (h1 :: h2 :: l')) ++
         mergesort (skipn (Nat.div2 (length (h1 :: h2 :: l'))) (h1 :: h2 :: l'))).
      * apply Permutation_app; assumption.
      * apply merge_permuta.
Qed.

Theorem mergesort_correto: forall l, Sorted le (mergesort l) /\ Permutation l (mergesort l).
Proof.
  intro l. split.
  - apply mergesort_sorted.
  - apply mergesort_perm.
Qed.

(** Repositório: %\url{https://github.com/flaviodemoura/merge_sort}% *)
Check mergesort_correto.
