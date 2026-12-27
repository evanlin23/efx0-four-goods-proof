# Possible simplifications

This change is not made in the paper. It is the form that the Lean proof uses (the number in brackets refers to `lean/DEVIATIONS.md`).

3. **Lemmas 4.1 and 4.4 [10].** The arguments for (V1), (V2) and (V3) are close to each other. One common lemma on changes of bases could serve both.
   Not adopted: the structure `Exchange` in Lean has the four hypotheses (E1) to (E4), and (E3) alone has a case distinction. Checking them for a run
   takes as much text as the present proof, and the reader would meet the conditions before their reason.
