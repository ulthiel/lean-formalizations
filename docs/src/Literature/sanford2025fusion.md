# Fusion categories over non-algebraically closed fields

[sanford2025fusion](@citet) develops fusion categories over arbitrary fields. Its definition of a
fusion category differs from the one in
[Fusion categories](../TensorCategory/Fusion.md#Fusion-and-weak-fusion-categories).

```comment
item: Definition 2.9

Sanford calls a rigid monoidal category over a field $k$ with $k$-bilinear tensor product
multifusion if it is separable over $k$ in the sense of
[sanford2025fusion; Definition A.16](@cite), and fusion if in addition $\mathbf 1$ is simple. The
weak multifusion categories of this manual are semisimple instead; over a perfect field the two
conditions agree, as Sanford notes after Example 2.14. A weak fusion category requires in addition
$\operatorname{End}(\mathbf 1)=k$. For Sanford, $\operatorname{End}(\mathbf 1)$ is a finite field
extension of $k$, which may be larger: the category of $(\mathbb C,\mathbb C)$-bimodules over
$\mathbb R$ is fusion over $\mathbb R$ in Sanford's sense
[sanford2025fusion; Example 2.13](@cite), with $\operatorname{End}(\mathbf 1)=\mathbb C$, and it
is not a weak fusion category. With such units, scalar extensions and Deligne products of fusion
categories are in general only multifusion.
```
