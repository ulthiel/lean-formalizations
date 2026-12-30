# Automorphisms of complex reflection groups

The formalization proves a variant of Theorem 1.3 of [marin2010automorphisms](@citet), on the
Galois automorphisms of irreducible reflection groups; see
[Reflection representations](../ReflectionRepresentations.md).

## Results

**Section 1.** The Galois automorphisms of a reflection group: the automorphisms $\varphi$ with $\chi\circ\varphi=\gamma\circ\chi$ for the reflection character $\chi$ and an automorphism $\gamma$ of the character field.\
Status: Formalized\
Manual: [Reflection representations › Galois automorphisms](../ReflectionRepresentations.md#Galois-automorphisms)\
Lean: [`ComplexReflectionGroup.galoisAut`](@lean)

**Theorem 1.3.** Every element of the Galois group of the character field is induced by an automorphism of the group, and the Galois automorphisms modulo the character-preserving ones form a group isomorphic to the Galois group.\
Status: Partially formalized (with Galois automorphisms in place of reflection-preserving ones)\
Manual: [Reflection representations › Galois automorphisms](../ReflectionRepresentations.md#Galois-automorphisms)\
Lean: [`ComplexReflectionGroup.exists_mulEquiv_charValue`](@lean), [`ComplexReflectionGroup.galoisAutQuotientEquiv`](@lean)

```comment
item: Theorem 1.3

Marin and Michel state the theorem for the group of automorphisms of an irreducible reflection
group that preserve the reflections. The formalization has the group of Galois automorphisms in
its place: the automorphisms $\varphi$ with $\chi\circ\varphi=\gamma\circ\chi$ for an
automorphism $\gamma$ of the character field [marin2010automorphisms; Section 1](@cite). By
[marin2010automorphisms; Theorem 1.2](@cite) the two groups agree; this is not formalized.
Marin and Michel prove the theorem case by case. The formalized proof derives it from the
uniqueness of irreducible reflection representations up to automorphisms,
[thiel2023complex; Corollary 2.56](@cite).

Lean: [`ComplexReflectionGroup.galoisAutQuotientEquiv`](@lean), [`ComplexReflectionGroup.exists_mulEquiv_charValue`](@lean).
```
