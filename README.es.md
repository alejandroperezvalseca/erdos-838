# Cotas para el coeficiente de Erdős y Hammer de subconjuntos convexos

[English](README.md) · [Artículo en inglés (PDF)](paper/erdos-hammer-838.pdf)

```math
\frac{25}{64}=0{,}390625 \;<\; c \;\le\; 0{,}4438584028
```

Tomamos $n$ puntos del plano sin tres alineados. Un subconjunto es *convexo* si ninguno de sus puntos está en la envolvente convexa de los demás. El vacío, los puntos sueltos y los pares cuentan como convexos, y los puntos no elegidos pueden estar en cualquier sitio. Sea $f(n)$ el menor número de subconjuntos convexos que puede tener un conjunto de $n$ puntos. La constante $c$ es el límite

```math
c=\lim_{n\to\infty}\frac{\log_2 f(n)}{(\log_2 n)^2},
```

de modo que $f(n)=2^{(c+o(1))(\log_2 n)^2}$. Estimar $f(n)$ es el [problema 838 de Erdős](https://www.erdosproblems.com/838), planteado por Erdős y Hammer. El valor exacto de $c$ sigue abierto.

## Estado

| Enunciado | Estado | Dónde |
|---|---|---|
| $3/8\le c\le 2349/5000$ | Demostrado en Lean 4, a partir del teorema de convergencia formalizado por Qin Zhao. No es una cota nueva, véanse los [antecedentes](#antecedentes) | [formal-inferior/](formal-inferior/README.md), [formal/](formal/README.md) |
| Dos equivalentes asintóticos de $\ln f(n)$ con errores explícitos | Demostrados en Lean 4 | [formal-inferior/](formal-inferior/README.md#two-equivalents-that-do-not-use-the-convergence-proof) y sección 9 del artículo |
| $c\le 0{,}4438584028$ | Demostración escrita con certificado exacto, fuera de Lean | Sección 7, [certificates/](certificates/README.md) |
| $c>25/64$ | Demostración escrita con certificado exacto, fuera de Lean | Sección 8, [certificates/](certificates/README.md) |
| El valor exacto de $c$ | Abierto | |

Alejandro Perez-Valseca eligió el problema y dirigió la investigación. OpenAI Codex (GPT-6.3-Astra) desarrolló los argumentos, el texto, los programas y las pruebas en Lean. Claude (Opus 5.6) hizo comprobaciones y revisión interna. **Ningún experto humano ha revisado este trabajo.** La cota inferior se apoya en una construcción de un manuscrito sin arbitraje de Howe, Huffman, Kohlmeyer y Kruer. Las partes de esa construcción que usamos están demostradas en Lean. Los argumentos de la sección 8 del artículo, que dan $25/64$, no lo están.

## Antecedentes

* [Erdős (1978)](https://users.renyi.hu/~p_erdos/1978-44.pdf), pp. 52 y 53, planteó con J. Hammer la estimación de $f(n)$, demostró que $n^{c_1\log n}<f(n)<n^{c_2\log n}$ y esperaba que el límite existiera.
* [Savova](https://github.com/NikolSavova/erdos-838-convex-subsets/tree/52159227983814f01cddb6478234eba2b8d3af15) (septiembre de 2026) demostró $c\le 1/2$. [Davis y OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md) (11 de diciembre de 2026) demostraron $c\ge 1056250/4215849$.
* [Howe, Huffman, Kohlmeyer y Kruer](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex) (12 de diciembre de 2026) demostraron que el límite existe. [Qin Zhao](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d) lo formalizó en Lean 4.
* [Ibáñez Sánchez](https://doi.org/10.5281/zenodo.25490913) (21 de diciembre de 2026) dio $c<0{,}466$, que ya descarta $1/2$, y $c\ge 3267/13000$.
* [wispiANt](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838) (22 de diciembre de 2026) demostró en Lean 4 que $3/8\le c\le 0{,}45373338733412$ y que $c$ se puede calcular con cualquier precisión prefijada. No hemos vuelto a compilar esa prueba.

Las cotas nuevas de este trabajo son $25/64<c$ y $c\le 0{,}4438584028$. Varios de los métodos ya aparecen en los dos últimos trabajos. La sección 1.2 del artículo dice cuáles. Hasta donde sabemos a 28 de diciembre de 2026, no se ha publicado ninguna cota mejor por ninguno de los dos lados.

## Cómo comprobarlo

Los certificados solo necesitan Python 3.10 o posterior. Cada cota tiene dos programas de comprobación con aritmética distinta. Todas las desigualdades se comprueban con enteros y fracciones.

```sh
git clone https://github.com/alejandroperezvalseca/erdos-838
cd erdos-838
sha256sum --check --quiet SHA256SUMS
python3 certificates/verify_theorem1.py
python3 certificates/verify_upper.py
python3 certificates/confirm_upper.py
python3 certificates/verify_lower.py
python3 certificates/confirm_lower.py
```

El primer programa tarda menos de un segundo y los otros cuatro, desde menos de un minuto hasta varios minutos cada uno, según el equipo. Se detienen con un error si falla alguna desigualdad. En [certificates/](certificates/README.md) se explica qué comprueba cada uno y qué salida se espera.

Hay además una [tercera comprobación](certificates/README.md#third-check) de las mismas desigualdades. La escribió otro agente de IA a partir del texto del artículo y de los archivos de datos, sin leer los cuatro programas anteriores. Necesita un compilador de C++, MPFR y GMP.

Las pruebas en Lean necesitan [Elan](https://github.com/leanprover/elan), conexión a la red y varios gigabytes de disco para Mathlib.

```sh
cd formal
lake exe cache get
lake env bash verify.sh
lake env python3 ../formal-inferior/verify_scale.py
lake env python3 ../formal-inferior/verify.py
```

Estos programas comprueban exactamente los enunciados formales de la tabla. No comprueban las dos cotas más finas.

Para volver a generar el artículo, ejecuta `pip install -r paper/requirements.txt` en un entorno virtual y después `python3 paper/build.py`.

## Cómo citarlo

```bibtex
@misc{PerezValseca2026ErdosHammer,
  author = {Perez-Valseca, Alejandro},
  title  = {Bounds for the {Erd\H{o}s--Hammer} coefficient of convex subsets},
  year   = {2026},
  month  = dec,
  url    = {https://github.com/alejandroperezvalseca/erdos-838}
}
```

Los mismos datos están en [CITATION.cff](CITATION.cff).

## Licencia

El código, los certificados y las pruebas en Lean se publican con la [licencia Apache 2.0](LICENSE). El texto y el PDF del artículo no están cubiertos por esta licencia. Los archivos derivados del trabajo de Qin Zhao figuran en [NOTICE](NOTICE), y se conservan su [licencia](formal-inferior/upstream/LICENSE) y su [aviso](formal-inferior/upstream/NOTICE).
