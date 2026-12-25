# DNR · Jedna uszkodzona kolumna i testy theta

[Nota do recenzji, 28 stron](DNR_jedna_kolumna_test_theta.pdf) · [Źródło](sprzecznosc.tex) · [Kod](check.py) · [Wyniki](wyniki.txt) · [Pakiet do pobrania](DNR_jedna_kolumna_test_theta_kontrola.zip)

**Stan badań z 25 grudnia 2026 r.** Wykluczyliśmy konkretne modele sztuczne jako reprezentacje rzeczywistej theta. Otwarte pozostaje wykluczenie dowolnej utraty dodatniości dla samej theta. Nie ma tu dowodu RH.

## Jak wrócić do pracy

Przeczytaj strony 1–2, a potem §§14, 15a, 15b i 15c. Jeżeli chcesz najpierw sprawdzić konstrukcję przykładu, zacznij od §1. Numery wzorów i rozdziałów poniżej dotyczą dołączonej noty. Do odtworzenia głównej redukcji nie potrzeba wcześniejszego czatu.

## Jak tu doszliśmy

Dla dodatniego jądra $h$ bierzemy $\beta_j=\int_0^\infty h(u)u^{2j}\,du/(2j)!$ dla $j\ge0$, z zerami dla indeksów ujemnych. Pole wykresu to $D_h(n,r)=\det[\beta_{n+j-i}]_{0\le i,j<r}$. Kolumna $n$ jest pełna, jeśli wszystkie jej pola są dodatnie dla $r\ge1$. Pytanie z wcześniejszych badań brzmiało, czy wszystkie kolumny poza jedną wymuszają znak tej ostatniej.

| Etap | Co sprawdzamy | Wniosek |
| --- | --- | --- |
| [A] §18a poprzedniej noty, tutaj §1 | Model Schura z ogonem geometrycznym spełnia Todę. Czy jego współczynniki są momentami dodatniego jądra? | Nierówność (1) wyklucza go już dla trzech sąsiednich momentów. Przy $N=15$ i $\varepsilon\le0{,}01$ wystarczy $m=17$. |
| [B] Model Gaussa, tutaj §2 | Parzystość i asymptotyczne znaki z wcześniejszego argumentu | Całka z ogona maleje zbyt wolno. |
| §§3–9a | Z theta budujemy $g$, potem zmieniamy dwa czynniki jego transformaty. Wzory (7)–(9) ustalają znaki. | Dla dostatecznie dużego $N$ i następnie dostatecznie dużego $R$ pierwsze zero pojawia się w $(N,R)$, a minus w $(N,R+1)$. Pozostałe kolumny są pełne. |
| §§2, 6, 8 | Pierwsza i druga pochodna przeskalowanej całki | Nowy model przechodzi test malejącego ogona. Łamie (3), bo $Q(h)<0{,}600$ przy progu ponad $0{,}603$. Także nieuszkodzone $g$ łamie (3), więc ten test rozróżnia jądra. |
| §§10–12a | [Deficyt I, wersja użyta w rachunku](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex) | Dwa obszary mają argument rzeczywisty. Przeniesienie analizy konturowej na zmienioną wagę w §12 jest warunkowe. Próg może zależeć od modelu. |
| §§13–13a | Zmieniamy skończenie wiele czynników samej theta, zachowując pozostałe. | Dokładność ogona wyklucza nietrywialną zmianę. Nie wolno przypisać takiej dokładności sztucznemu jądru po wyprostowaniu hipotetycznej pary. |
| §§14–15c | Jaką informację niosą pozostałe kolumny? | Wzór (20) rozdziela wkłady par. Ta część jest niezależna od warunkowego §12. |

[A] to „Ile kolumn wykresu DNR można domknąć?”, [B] to „Jak ukryć pierwszy minus w jednej kolumnie”. Definicje i testy potrzebne do ich odrzucenia są w §§1–2. Pełny wykaz źródeł zawiera §16.

## Miejsce wznowienia analizy

Dla rzeczywistej theta z §2 piszemy $D=D_\Phi$. Zamiast samych znaków potrzebujemy liczb

$$
A_n=\limsup_{r\to\infty}\left(\frac{\max(D(n,r),0)}{D(0,r)}\right)^{1/r},\qquad
\mathcal W(t)=\sup_{n\ge0} t^{2n}A_n.
$$

1. Zweryfikuj przejście od prostokątów Schura (7) do (15). Przy ścisłej przerwie między modułami granicę daje zbieżny iloczyn. Przy remisie koszt wielomianowy znika po wyciągnięciu pierwiastka. Jeżeli $t_N=t_{N+1}$, można usunąć $A_N$ z supremum. Sam brak dowodu znaku kolumny nie gwarantuje remisu.
2. W §15a scałkuj (15) dla każdego czynnika i porównaj z pierwszym współczynnikiem iloczynu Hadamarda. W (20) każde zero $1/2+\mu+i\gamma$ z $\mu,\gamma>0$ wnosi $\mu^2/(\gamma^2+\mu^2)^2$. Nie ma kasowania między parami. W §15b wniosek o oscylacji konkretnej kolumny wymaga dokładnie dwóch liter o danym module.
3. **Otwarte zadanie** polega na uzyskaniu niezależnego górnego oszacowania

$$
\int_0^\infty \frac{2\log\mathcal W(t)}{t^3}\,dt\ \le\ \frac{\beta_1}{\beta_0}.
$$

W pełnej wersji ta nierówność jest przez (20) równoważna RH. W §15c ograniczono jedynie prawą stronę między 0,00577624827885 i 0,00577624827886. Dowolnie małe dodatnie wkłady par mogą zmieścić się w błędzie liczbowym. Alternatywny cel (19) wymaga jednostronnej kontroli z dokładnością lepszą niż $1/s^2$.

**Pierwszy krok do sprawdzenia.** Z Tody na trzech pełnych sąsiednich kolumnach wynika malejący iloraz $D(n,r+1)/D(n,r)$. Wyprowadź stąd górne ograniczenia $A_n$ dla skończonych wysokości i zbadaj ich błąd po scałkowaniu. Osobno potraktuj sąsiadów pominiętej kolumny i ogon po $n$. W (10) rośnie liczba całkowań, a tutaj przy ustalonym $n$ rośnie $r$. Potrzebne jest uzasadnienie przejścia między tymi zakresami.

## Odtworzenie obliczeń

Z katalogu głównego repozytorium, w Pythonie 3.10+ bez optymalizacji, z samą biblioteką standardową

```bash
cd papers/dnr-one-column
sha256sum -c SHA256SUMS
python3 check.py > lokalne.txt
diff -u wyniki.txt lokalne.txt
```

Oczekiwany jest brak różnic. Skrypt sprawdza liczby z §§1, 5–6 i 15c. Nie weryfikuje oszacowania lewej strony (20) ani analizy konturowej. Aby zbudować PDF, wykonaj dwukrotnie w tym samym katalogu

```bash
xelatex -interaction=nonstopmode -halt-on-error sprzecznosc.tex
```

Wynik to sprzecznosc.pdf. Sumy kontrolne dotyczą opublikowanych plików. Ponowna kompilacja może zmienić metadane PDF.
