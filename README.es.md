# Cotas para el coeficiente de Erdős y Hammer de subconjuntos convexos

[English](README.md) · [Perfiles ordenados, en inglés (PDF)](ordered/ordered.pdf) · [Densidades de entrada, en inglés (PDF)](entrance/entrance.pdf) · [Inversión de las puertas, en inglés (PDF)](reversal/reversal.pdf) · [Márgenes de la cuadratura, en inglés (PDF)](margins/margins.pdf) · [Tres tramos lineales, en inglés (PDF)](thirds/thirds.pdf) · [Marcas emparejadas, en inglés (PDF)](paired/paired.pdf) · [Cuatro parábolas, en inglés (PDF)](quadratics/quadratics.pdf) · [Más allá del corte, en inglés (PDF)](excess/excess.pdf) · [Corte según la marca, en inglés (PDF)](marks/marks.pdf) · [Términos de frontera, en inglés (PDF)](boundary/boundary.pdf) · [Marca media, en inglés (PDF)](mean/mean.pdf) · [Logaritmo truncado, en inglés (PDF)](logarithm/logarithm.pdf) · [Perfiles de entrada, en inglés (PDF)](profiles/profiles.pdf) · [Nuevas cotas, en inglés (PDF)](updates/updates.pdf) · [Suplemento en inglés (PDF)](supplement/supplement.pdf) · [Cotas más precisas, en inglés (PDF)](sharper-bounds/sharper-bounds.pdf) · [Primer artículo, en inglés (PDF)](paper/erdos-hammer-838.pdf)

```math
0{,}40118 \;<\; c \;<\; 0{,}44320
```

Tomamos $n$ puntos del plano sin tres alineados. Un subconjunto es *convexo* si ninguno de sus puntos está en la envolvente convexa de los demás. El vacío, los puntos sueltos y los pares cuentan como convexos, y los puntos no elegidos pueden estar en cualquier sitio. Sea $f(n)$ el menor número de subconjuntos convexos que puede tener un conjunto de $n$ puntos. La constante $c$ es el límite

```math
c=\lim_{n\to\infty}\frac{\log_2 f(n)}{(\log_2 n)^2},
```

de modo que $f(n)=2^{(c+o(1))(\log_2 n)^2}$. Estimar $f(n)$ es el [problema 838 de Erdős](https://www.erdosproblems.com/838), planteado por Erdős y Hammer. El valor exacto de $c$ sigue abierto.

El repositorio contiene dos artículos, un suplemento y catorce notas.

* La [nota sobre los perfiles ordenados](ordered/README.md) eleva la cota inferior de $0{,}4010393296125924$ a $0{,}4011813339411000$. El orden de las marcas permite descartar combinaciones imposibles. Cinco perfiles nuevos permiten elegir pendientes distintas en los tres tramos de cada intervalo.
* La [nota sobre las densidades de entrada](entrance/README.md) eleva la cota inferior de $0{,}4008722360605174$ a $0{,}4010393296125924$. Usa la densidad a la entrada de cada sección en 79 filas. En las otras 22 mantiene una marca fija mientras varía la otra.
* La [nota sobre la inversión de las puertas](reversal/README.md) eleva la cota inferior de $0{,}4008016101093405$ a $0{,}4008722360605174$. Afina las estimaciones de 22 filas y usa la inversión para elegir pendientes distintas en los escalones y las esquinas. El cálculo final emplea 101 filas.
* La [nota sobre los márgenes de la cuadratura](margins/README.md) eleva la cota inferior de $0{,}4007740732429933$ a $0{,}4008016101093405$. Aprovecha el margen que quedaba en 22 desigualdades ya comprobadas para mejorar sus coeficientes. Con la tabla impresa de la nota anterior ya se obtiene $0{,}4008003873218346$.
* La [nota sobre tres tramos lineales](thirds/README.md) eleva la cota inferior de $0{,}4001976159357835$ a $0{,}4007740732429933$. Un perfil convexo con tres tramos lineales reduce el coste en cada una de las 22 desigualdades de las marcas emparejadas. Se conservan las otras 27.
* La [nota sobre marcas emparejadas](paired/README.md) eleva la cota inferior de $0{,}3986897018363723$ a $0{,}4001976159357835$, por encima de $2/5$. Al emparejar cada marca $p$ con $p/(2-p)$ se obtienen 22 desigualdades nuevas que sustituyen a las 15 primeras de la nota anterior. Se conservan las otras 27.
* La [nota sobre cuatro parábolas](quadratics/README.md) eleva la cota inferior de $0{,}3972461239671347$ a $0{,}3986897018363723$. Al minimizar cuatro funciones cuadráticas se obtienen 13 desigualdades que sustituyen a las 41 primeras de la nota anterior. Se conservan las otras 29. La prueba ya no necesita las tablas de perfiles de entrada ni la estimación integral de la marca media.
* La [nota sobre el resto tras el corte](excess/README.md) eleva la cota inferior de $0{,}3970532136311814$ a $0{,}3972461239671347$. Al conservar un término positivo tras el corte se obtienen 25 desigualdades nuevas. Junto con otras 45 ya demostradas, dan la nueva cota.
* La [nota sobre el corte según la marca](marks/README.md) eleva la cota inferior de $0{,}3968372224337999$ a $0{,}3970532136311814$. El punto en el que se trunca el logaritmo varía ahora con la marca. Una estimación de la media ponderada da las 21 primeras desigualdades de las 68 que usa la demostración.
* La [nota sobre los términos de frontera](boundary/README.md) eleva la cota inferior de $0{,}3961136913617790$ a $0{,}3968372224337999$. Conservar los términos cuadráticos en las puertas de un pasillo y usar una prueba con funciones aditivas permite obtener 29 desigualdades en lugar de dos. La nota también afina la estimación de la marca media.
* La [nota sobre la marca media](mean/README.md) eleva la cota inferior de $0{,}3960023296403324$ a $0{,}3961136913617790$. Una cota para la media de dos parámetros da 17 desigualdades que sustituyen a las 33 de la nota anterior.
* La [nota sobre el logaritmo truncado](logarithm/README.md) eleva la cota inferior de $0{,}39511$ a $0{,}3960023296403324$. Demuestra a mano una familia de desigualdades y combina 33 de ellas con 22 obtenidas de los perfiles de entrada y dos por ensanchamiento.
* La [nota sobre los perfiles de entrada](profiles/README.md) eleva la cota inferior de $0{,}39504$ a $0{,}39511$. Aprovecha el orden de los valores al inicio de cada sección para obtener once desigualdades nuevas.
* La [nota](updates/README.md) mejora las dos cotas. Para la inferior aprovecha los márgenes de los cálculos del suplemento. Para la superior sustituye el reparto de la parte II del segundo artículo.
* El [suplemento](supplement/README.md) eleva la cota inferior de $0{,}393634$ a $0{,}395009$. Usa la parte I del segundo artículo.
* [Sharper bounds for the convex subset constant in Erdős problem 838](sharper-bounds/README.md) demuestra $0{,}393634<c\le 0{,}44326$.
* [Bounds for the Erdős–Hammer coefficient of convex subsets](paper/erdos-hammer-838.pdf), el primer artículo, demuestra $25/64<c\le 0{,}4438584028$. No depende del segundo. Su versión 1.0.0 se conserva en la etiqueta [v1.0.0](https://github.com/alejandroperezvalseca/erdos-838/tree/v1.0.0).

## Estado

| Enunciado | Estado | Dónde |
|---|---|---|
| $c>0{,}40118$ | Demostración escrita con dos comprobaciones del ahorro y dos evaluaciones. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Perfiles ordenados](ordered/README.md) |
| $c>0{,}401$ | Demostración escrita con dos comprobaciones del ahorro y dos evaluaciones. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Densidades de entrada](entrance/README.md) |
| $c>0{,}40087$ | Demostración escrita y dos evaluaciones con la cuadratura anterior. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Inversión de las puertas](reversal/README.md) |
| $c>0{,}4008$ | Demostración escrita y dos evaluaciones con la cuadratura anterior. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Márgenes de la cuadratura](margins/README.md) |
| $c>0{,}40077$ | Demostración escrita con comprobaciones separadas de la estimación integral y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Tres tramos lineales](thirds/README.md) |
| $c>0{,}40019$ | Demostración escrita con comprobaciones separadas de la estimación integral y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Marcas emparejadas](paired/README.md) |
| $c>0{,}39868$ | Demostración escrita con comprobaciones separadas de la estimación integral y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Cuatro parábolas](quadratics/README.md) |
| $c>0{,}39724$ | Demostración escrita con comprobaciones separadas de la estimación integral y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Más allá del corte](excess/README.md) |
| $c>0{,}39705$ | Demostración escrita con comprobaciones separadas de la estimación integral y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Corte según la marca](marks/README.md) |
| $c>0{,}39683$ | Demostración escrita con comprobaciones separadas del criterio cuadrático y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Términos de frontera](boundary/README.md) |
| $c>0{,}39611$ | Demostración escrita con comprobaciones separadas de la desigualdad integral y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Marca media](mean/README.md) |
| $c>0{,}396$ | Demostración escrita con comprobaciones separadas de las tablas nuevas y de la cota final. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Logaritmo truncado](logarithm/README.md) |
| $c>0{,}39511$ | Demostración escrita con dos cálculos exactos independientes. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Perfiles de entrada](profiles/README.md) |
| $c<0{,}44320$ | Demostración escrita con un nuevo certificado exacto comprobado por los dos programas de la cota superior. Fuera de Lean | [Nota](updates/README.md#section-6), sección 6 |
| $c>0{,}39504$ | Demostración escrita a partir de las tablas verificadas del suplemento y dos programas para los cálculos nuevos. Depende de un manuscrito sin arbitraje. Fuera de Lean | [Nota](updates/README.md), secciones 1 a 5 |
| $c\le 0{,}44326$ | Demostración escrita con certificado exacto, fuera de Lean | [sharper-bounds/](sharper-bounds/README.md), parte II |
| $c>0{,}395009$ | Demostración escrita con aritmética de intervalos y dos programas independientes para comprobar la malla. Se apoya en un manuscrito sin arbitraje. Fuera de Lean | [Suplemento](supplement/README.md) |
| $c>0{,}393634$ | Demostración escrita con certificado exacto, fuera de Lean. Se apoya en un manuscrito sin arbitraje | [sharper-bounds/](sharper-bounds/README.md), parte I |
| $3/8\le c\le 2349/5000$ | Demostrado en Lean 4, a partir del teorema de convergencia formalizado por Qin Zhao. No es una cota nueva, véanse los [antecedentes](#antecedentes) | [formal-inferior/](formal-inferior/README.md), [formal/](formal/README.md) |
| Dos equivalentes asintóticos de $\ln f(n)$ con errores explícitos | Demostrados en Lean 4 | [formal-inferior/](formal-inferior/README.md#two-equivalents-that-do-not-use-the-convergence-proof) y sección 9 del primer artículo |
| $c\le 0{,}4438584028$ | Demostración escrita con certificado exacto, fuera de Lean | Sección 7 del primer artículo, [certificates/](certificates/README.md) |
| $c>25/64$ | Demostración escrita con certificado exacto, fuera de Lean. Se apoya en un manuscrito sin arbitraje | Sección 8 del primer artículo, [certificates/](certificates/README.md) |
| El valor exacto de $c$ | Abierto | |

Alejandro Perez-Valseca eligió el problema y dirigió la investigación. OpenAI Codex (GPT-6.3-Astra) desarrolló los argumentos, el texto, los programas y las pruebas en Lean. Claude (Opus 5.6) hizo comprobaciones y revisión interna. Codex escribió la sección 10 del segundo artículo. Claude propuso tomar $Z=0$ en la notación de trabajo. Claude y Codex revisaron y editaron la versión 2.1.0. Codex desarrolló el suplemento y la primera nota y realizó las revisiones internas. Para la nota sobre los perfiles de entrada, Codex desarrolló el argumento y escribió los dos programas. Claude redactó la nota. Para las notas sobre el logaritmo truncado, la marca media, los términos de frontera, el corte según la marca, el resto tras el corte, las cuatro parábolas, las marcas emparejadas, los tres tramos lineales, los márgenes de la cuadratura, la inversión de las puertas, las densidades de entrada y los perfiles ordenados, Codex desarrolló los argumentos, los datos y los programas. Claude redactó los textos. **Ningún experto humano ha revisado este trabajo.** Las diecisiete cotas inferiores de los textos se apoyan en una construcción de un manuscrito sin arbitraje de Howe, Huffman, Kohlmeyer y Kruer. Las partes de esa construcción que usa el primer artículo están demostradas en Lean. Los argumentos de su sección 8, que dan $25/64$, no lo están. El segundo artículo, el suplemento y las catorce notas carecen de formalización en Lean.

## Antecedentes

* [Erdős (1978)](https://users.renyi.hu/~p_erdos/1978-44.pdf), pp. 52 y 53, planteó con J. Hammer la estimación de $f(n)$, demostró que $n^{c_1\log n}<f(n)<n^{c_2\log n}$ y esperaba que el límite existiera.
* [Savova](https://github.com/NikolSavova/erdos-838-convex-subsets/tree/52159227983814f01cddb6478234eba2b8d3af15) (septiembre de 2026) demostró $c\le 1/2$. [Davis y OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md) (11 de diciembre de 2026) demostraron $c\ge 1056250/4215849$.
* [Howe, Huffman, Kohlmeyer y Kruer](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex) (12 de diciembre de 2026) demostraron que el límite existe. [Qin Zhao](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d) lo formalizó en Lean 4.
* [Ibáñez Sánchez](https://doi.org/10.5281/zenodo.25490913) (21 de diciembre de 2026) dio $c<0{,}466$, que ya descarta $1/2$, y $c\ge 3267/13000$.
* [wispiANt](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838) (22 de diciembre de 2026) demostró en Lean 4 que $3/8\le c\le 0{,}45373338733412$ y que $c$ se puede calcular con cualquier precisión prefijada. No hemos vuelto a compilar esa prueba.

El primer artículo demuestra $25/64<c\le 0{,}4438584028$ y el segundo $0{,}393634<c\le 0{,}44326$. Varios de los métodos ya aparecen en los dos últimos trabajos. La sección 1.2 del primer artículo y la 1.1 del segundo dicen cuáles.

## Cómo comprobarlo

Los certificados del primer artículo solo necesitan Python 3.10 o posterior. Cada cota tiene dos programas de comprobación con aritmética distinta. Todas las desigualdades se comprueban con enteros y fracciones.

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

El segundo artículo tiene sus propios certificados. Los tres primeros programas corresponden a la cota $0{,}393634$ y el último a $0{,}44326$. Los dos primeros necesitan además un compilador de C++17.

```sh
python3 sharper-bounds/certificates/lower/verify.py
python3 -I -B sharper-bounds/certificates/widening/verify.py
python3 -I -B sharper-bounds/certificates/widening/evaluate.py
python3 sharper-bounds/certificates/upper/verify.py
```

El [segundo artículo](sharper-bounds/README.md#how-to-check-it) incluye también comprobadores independientes para el lema 6, la sección 10 y la cota superior.

El [suplemento](supplement/README.md#reproduce-the-calculations) incluye las comprobaciones de las reducciones, dos programas para verificar la malla y la evaluación final. Las instrucciones usan Python 3.14 y compiladores de C++20.

Para comprobar la [nota](updates/README.md), conserva los resultados de ambos cálculos de la malla del suplemento una vez verificados. La guía explica cómo recuperar los márgenes, comprobar la cola y repetir el cálculo independiente. Para comprobar el nuevo reparto, ejecuta ambas órdenes desde la raíz del repositorio.

```sh
python3 -I -B updates/verify.py
python3 -I -B updates/verify.py --independent
```

La [nota sobre los perfiles de entrada](profiles/README.md) usa tres archivos de datos del segundo artículo. Para comprobar las once desigualdades nuevas y la evaluación final, ejecuta ambos programas desde la raíz del repositorio. La guía enumera las verificaciones previas de las que dependen.

```sh
python3 -I -B profiles/verify.py
python3 -I -B profiles/independent/check.py
```

La [nota sobre el logaritmo truncado](logarithm/README.md) añade dos tablas. Para comprobarlas y verificar la cota final, ejecuta los cuatro comandos siguientes. Las comprobaciones locales requieren un compilador de C++17 con `__int128`. La guía enumera los resultados previos que se usan.

```sh
python3 -I -B logarithm/local.py
python3 -I -B logarithm/verify.py
python3 -I -B logarithm/independent/local.py
python3 -I -B logarithm/independent/check.py
```

La [nota sobre la marca media](mean/README.md) usa las mismas tablas. Los cuatro programas siguientes verifican la nueva desigualdad integral y calculan la cota con dos métodos diferentes. Solo necesitan la biblioteca estándar de Python.

```sh
python3 -I -B mean/quadrature.py
python3 -I -B mean/verify.py
python3 -I -B mean/independent/quadrature.py
python3 -I -B mean/independent/check.py
```

La [nota sobre los términos de frontera](boundary/README.md) usa nuevos árboles de subdivisión y un criterio para funciones aditivas. Los cuatro programas siguientes comprueban el nuevo par y evalúan las 65 filas por dos métodos. Necesitan la biblioteca estándar de Python y un compilador de C++17 con `__int128` y aritmética binaria de 64 bits según IEEE 754.

```sh
python3 -I -B boundary/trees.py
python3 -I -B boundary/verify.py
python3 -I -B boundary/independent/trees.py
python3 -I -B boundary/independent/check.py
```

La [nota sobre el corte según la marca](marks/README.md) usa dos mallas distintas para comprobar la media ponderada y dos evaluaciones de la cota final. Estos cuatro programas solo necesitan Python 3.10 o posterior y su biblioteca estándar.

```sh
python3 -I -B marks/quadrature.py
python3 -I -B marks/verify.py
python3 -I -B marks/independent/quadrature.py
python3 -I -B marks/independent/check.py
```

La [nota sobre el resto tras el corte](excess/README.md) comprueba una desigualdad integral para tres valores del parámetro en dos mallas distintas y evalúa las 70 filas por dos vías. Estos programas solo necesitan Python 3.10 o posterior y su biblioteca estándar.

```sh
python3 -I -B excess/quadrature.py
python3 -I -B excess/verify.py
python3 -I -B excess/independent/quadrature.py
python3 -I -B excess/independent/check.py
```

La [nota sobre cuatro parábolas](quadratics/README.md) comprueba las 13 desigualdades nuevas en dos mallas distintas y evalúa las 42 filas por dos vías. Estos programas solo necesitan Python 3.10 o posterior y su biblioteca estándar.

```sh
python3 -I -B quadratics/quadrature.py
python3 -I -B quadratics/verify.py
python3 -I -B quadratics/independent/quadrature.py
python3 -I -B quadratics/independent/check.py
```

La [nota sobre marcas emparejadas](paired/README.md) comprueba las 22 desigualdades nuevas en dos mallas distintas y evalúa las 49 filas por dos vías. Estos programas solo necesitan Python 3.10 o posterior y su biblioteca estándar.

```sh
python3 -I -B paired/quadrature.py
python3 -I -B paired/verify.py
python3 -I -B paired/independent/quadrature.py
python3 -I -B paired/independent/check.py
```

La [nota sobre tres tramos lineales](thirds/README.md) aplica las mismas cuatro comprobaciones con otro perfil y otra partición. Se necesita Python 3.10 o posterior.

```sh
python3 -I -B thirds/quadrature.py
python3 -I -B thirds/verify.py
python3 -I -B thirds/independent/quadrature.py
python3 -I -B thirds/independent/check.py
```

La [nota sobre los márgenes de la cuadratura](margins/README.md) usa los resultados de la comprobación finita anterior. Los dos programas siguientes evalúan ambas variantes con Python 3.10 o posterior.

```sh
python3 -I -B margins/verify.py
python3 -I -B margins/independent/check.py
```

La [nota sobre la inversión de las puertas](reversal/README.md) usa la misma cuadratura. Los dos programas siguientes solo necesitan Python 3.10 o posterior.

```sh
python3 -I -B reversal/verify.py
python3 -I -B reversal/independent/check.py
```

La [nota sobre las densidades de entrada](entrance/README.md) explica cómo calcular los ahorros con C++17 y Python. Para comprobar la cota a partir de las tablas guardadas basta Python 3.10 o posterior.

```sh
python3 -I -B entrance/verify.py
python3 -I -B entrance/independent/check.py
```

La [nota sobre los perfiles ordenados](ordered/README.md) explica cómo calcular los ahorros con C++17 y Python. Para comprobar la cota a partir de las tablas guardadas basta Python 3.10 o posterior.

```sh
python3 -I -B ordered/verify.py
python3 -I -B ordered/independent/check.py
```

Las pruebas en Lean necesitan [Elan](https://github.com/leanprover/elan), conexión a la red y varios gigabytes de disco para Mathlib.

```sh
cd formal
lake exe cache get
lake env bash verify.sh
lake env python3 ../formal-inferior/verify_scale.py
lake env python3 ../formal-inferior/verify.py
```

Estos programas comprueban exactamente los enunciados formales de la tabla. No comprueban las demás cotas de la tabla.

Para volver a generar los artículos, ejecuta `pip install -r paper/requirements.txt` en un entorno virtual y después `python3 paper/build.py` y `python3 sharper-bounds/build.py`. El [suplemento](supplement/README.md#rebuild-the-pdf), la [primera nota](updates/README.md#rebuild-the-pdf), la [nota sobre los perfiles de entrada](profiles/README.md), la [nota sobre el logaritmo truncado](logarithm/README.md), la [nota sobre la marca media](mean/README.md), la [nota sobre los términos de frontera](boundary/README.md), la [nota sobre el corte según la marca](marks/README.md), la [nota sobre el resto tras el corte](excess/README.md), la [nota sobre cuatro parábolas](quadratics/README.md), la [nota sobre marcas emparejadas](paired/README.md), la [nota sobre tres tramos lineales](thirds/README.md), la [nota sobre los márgenes de la cuadratura](margins/README.md), la [nota sobre la inversión de las puertas](reversal/README.md), la [nota sobre las densidades de entrada](entrance/README.md) y la [nota sobre los perfiles ordenados](ordered/README.md) tienen instrucciones propias para generar sus PDF.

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

El código, los certificados y las pruebas en Lean se publican con la [licencia Apache 2.0](LICENSE). Los textos y los PDF de los dos artículos, del suplemento y de las catorce notas no están cubiertos por esta licencia. Los archivos derivados del trabajo de Qin Zhao figuran en [NOTICE](NOTICE), y se conservan su [licencia](formal-inferior/upstream/LICENSE) y su [aviso](formal-inferior/upstream/NOTICE).
