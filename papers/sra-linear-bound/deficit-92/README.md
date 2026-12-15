# Etap 92. Potęgowa osłona błędu liczby całkowań

[PDF (24 s.)](Sra_etap92.pdf) · [Tekst na GitHubie](Sra_etap92.md) · [Źródło XeLaTeX](Sra_etap92.tex)

Odrębne rozwinięcie [etapu 88](../deficit-88/Sra_etap88.pdf). Przy założeniach §1 uzyskujemy osłonę błędu bezwzględnego $O(r^{1-\delta/2})$ dla pewnego $\delta>0$. Ten argument nie jest używany w [etapie 93](../deficit-93/Sra_etap93.pdf) ani w dalszych wnioskach o zaokrąglaniu.

Testy dotyczą momentów kątowych w modelu granicznym, zaokrągleń i sektora w arytmetyce Arb oraz przesuniętej wagi odwrotnej transformaty Laplace’a na wymiernym przykładzie.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[bl92.py](bl92.py) · [bl92.log](bl92.log) · [weight92.py](weight92.py) · [weight92.log](weight92.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 bl92.py | cmp - bl92.log
python3 weight92.py | cmp - weight92.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
