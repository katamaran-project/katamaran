# PLAN-cleanup-2 F4: the `clem_arrv_*_sound` prologues (SpecIris.v), replaced

Replaced 2026-11-20 by the local tactics `clem_open`, `clemv_open`,
`arrv_open a n e` and `arrv_syncd` (defined right after `arrv_sync` in
`SpecIris.v`). Base commit 07f278cb. Not compiled when written (Emiel's
blind-edit mode); the final full build checks it.

`arrv_open` names the right halves of the RelVal pairs freshly (`?`) instead of
`a'`/`n'`/`e'`; no rewritten proof referred to those names (checked by grep).
Proofs that DO name them (`clem_arrv_empty_sound` `subst a'`, `of_bytes`,
`of_bytes_any`, `of_bytes_al`, `empty_elim`, `count0`, `word_of_bytes1`) keep
their own destructs.

The removed lines (`-`), verbatim, with their replacements (`+`):

```diff
@@ -501,4 +512,2 @@ (clem_arrv_take_first_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv interp_ptstomem].
-      iIntros "[Harr [%Hne _]]". arrv_sync "Harr". pdup.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv interp_ptstomem].
+      iIntros "[Harr [%Hne _]]". arrv_syncd "Harr".
@@ -513,4 +522,2 @@ (clem_arrv_add_first_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv interp_ptstomem].
-      iIntros "[Harr [Hc [%Hr _]]]". arrv_sync "Harr". pdup.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv interp_ptstomem].
+      iIntros "[Harr [Hc [%Hr _]]]". arrv_syncd "Harr".
@@ -523,4 +530,2 @@ (clem_arrv_add_last_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv interp_ptstomem].
-      iIntros "[Harr [Hc [%Hr _]]]". arrv_sync "Harr". pdup.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv interp_ptstomem].
+      iIntros "[Harr [Hc [%Hr _]]]". arrv_syncd "Harr".
@@ -824,4 +829,2 @@ (clem_arrv_take_last_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv interp_ptstomem].
-      iIntros "[Harr [%Hne _]]". arrv_sync "Harr". pdup.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv interp_ptstomem].
+      iIntros "[Harr [%Hne _]]". arrv_syncd "Harr".
@@ -836,4 +839,2 @@ (clem_arrv_nonempty_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv].
-      iIntros "[Harr [%Hne _]]". arrv_sync "Harr". pdup.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv].
+      iIntros "[Harr [%Hne _]]". arrv_syncd "Harr".
@@ -847 +848 @@ (clem_arrv_empty_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
@@ -858 +859 @@ (clem_arrv_empty_elim_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
@@ -861 +862 @@
-      iIntros "Harr". arrv_sync "Harr". pdup. iDestruct (interp_arrv_empty_elim with "Harr") as %Hae.
+      iIntros "Harr". arrv_syncd "Harr". iDestruct (interp_arrv_empty_elim with "Harr") as %Hae.
@@ -874 +875 @@ (clem_arrv_count0_sound)
-      intros ι. destruct_syminstance ι. destruct w as [|w].
+      clem_open. destruct w as [|w].
@@ -878 +879 @@
-      iIntros "[Harr _]". arrv_sync "Harr". pdup.
+      iIntros "[Harr _]". arrv_syncd "Harr".
@@ -891,4 +892,2 @@ (clem_arrv_flip_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv].
-      iIntros "Harr". arrv_sync "Harr". pdup. by iApply interp_arrv_flip.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv].
+      iIntros "Harr". arrv_syncd "Harr". by iApply interp_arrv_flip.
@@ -900,2 +899,2 @@ (clem_arrv_join_sound)
-      intros ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
+      clem_open.
+      arrv_open a n e;
@@ -910,2 +909,2 @@ (clem_arrv_split_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e']; destruct k as [k k'];
+      clemv_open.
+      arrv_open a n e; destruct k as [k k'];
@@ -915 +914 @@
-      arrv_sync "Harr". pdup.
+      arrv_syncd "Harr".
@@ -1129,4 +1128,2 @@ (clem_arrv_to_bytes_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv].
-      iIntros "Harr". arrv_sync "Harr". pdup. by iApply interp_arrv_to_bytes.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv].
+      iIntros "Harr". arrv_syncd "Harr". by iApply interp_arrv_to_bytes.
@@ -1149 +1146 @@ (clem_arrv_of_bytes_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
@@ -1166,4 +1163,2 @@ (clem_arrv_empty_at_sound)
-      intros ι. cbv [clemv_ctx] in ι. destruct_syminstance ι.
-      destruct a as [a a']; destruct n as [n n']; destruct e as [e e'];
-        cbn -[interp_arrv].
-      iIntros "Harr". arrv_sync "Harr". pdup. iFrame "Harr". iApply interp_arrv_empty.
+      clemv_open. arrv_open a n e; cbn -[interp_arrv].
+      iIntros "Harr". arrv_syncd "Harr". iFrame "Harr". iApply interp_arrv_empty.
@@ -1191 +1186 @@ (clem_arrv_regroup_cons_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
@@ -1200 +1195 @@ (clem_arrv_word_of_bytes1_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
@@ -1202 +1197 @@
-      iIntros "Harr". arrv_sync "Harr". pdup.
+      iIntros "Harr". arrv_syncd "Harr".
@@ -1268 +1263 @@ (clem_arrv_of_bytes_any_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
@@ -1327 +1322 @@ (clem_arrv_of_bytes_al_sound)
-      intros ι. destruct_syminstance ι.
+      clem_open.
```
