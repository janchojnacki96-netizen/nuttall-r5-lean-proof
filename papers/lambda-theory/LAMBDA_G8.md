# G8. Formalizacja kryterium bloków w Lean 4

26 grudnia 2026 · [bloki](Lambda.lean) · [różnice](LambdaRolle.lean) · [twierdzenie 1 z VI](LAMBDA_VI.md)

W Lean sprawdzono implikację 2 ⇒ 3 z twierdzenia 1, wariant dla odcinków dwójkowych oraz krok redukcji liczby zmian znaku w §3. Weryfikacja obejmuje dla wszystkich rozmiarów część kombinatoryczną zależną tylko od znaków. Część analityczna, która łączy bloki z zerami funkcji dzeta, pozostaje w dowodzie papierowym z VI.

## Dokładne znaczenie danych

Wstawiamy $S(n,r)=\operatorname{sgn}D(n,r)$ o wartościach $-1,0,1$. Kod dopuszcza dowolny typ z rozstrzygalną równością i wyróżnionym zerem. Funkcja `edge` zwraca zero dokładnie wtedy, gdy $S(n,r)=S(n,r+1)\ne0$, w pozostałych przypadkach 1. Dla znaku rzeczywistego wyznacznika jest więc wskaźnikiem $D(n,r)D(n,r+1)\le0$. W kodzie do parametru `D` wstawia się zakodowane znaki. Wstawienie samych liczb przed wyliczeniem znaku zmieniłoby treść testu.

Niech

$$
E_n(R)=\sum_{r=1}^R\mathbf1_{D(n,r)D(n,r+1)\le0},
\qquad C_N(R)=\sum_{n=1}^N E_n(R).
$$

Są to odpowiednio `total (edge zero D n) R` i `total (joint zero D N) R`. Wspólna pozycja błędna w dwóch kolumnach jest liczona dwa razy. Predykat `Block zero D N u L` oznacza stały ścisły znak osobno w każdej z pierwszych $N$ kolumn na $L+1$ pozycjach od $u+1$ do $u+L+1$ włącznie. W szczególności są to $L$ kolejnych przejść, co wyjaśnia przesunięcie indeksów.

## Pięć sprawdzonych twierdzeń o blokach

| Nazwa w przestrzeni Lambda | Wniosek |
|---|---|
| `common_blocks` | Jeśli dla każdego $n\ge1$ i $K\in\mathbb N$ od pewnego miejsca $K E_n(R)\le R$, to dla dowolnych $N,T$ i $L>0$ istnieje blok z $u\ge T$. |
| `dyadic_iff_sparse` | Dla dowolnego ciągu nieujemnych liczb całkowitych o sumach częściowych $E(R)$ warunek $E(R)=o(R)$ jest równoważny $E(2R)-E(R)=o(R)$. Oba zapisy w Lean są sformułowane z mnożnikiem $K$ i nierównością całkowitą. |
| `dyadic_blocks` | Do uzyskania wspólnych bloków wystarczy powyższy warunek na odcinkach $(R,2R]$ dla każdej kolumny oddzielnie. |
| `count_of_forbidden` | Jeśli nie ma bloku dla żadnego $u\ge T$, to dla każdego $b\ge0$ zachodzi $C_N(T+bL)-C_N(T)\ge b$. |
| `finite_blocks` | Z jednej nierówności $C_N(T+bL)-C_N(T)<b$ wynika istnienie bloku z $T\le u$ i $u+L\le T+bL$. |

Ostatni wiersz daje jeszcze jeden sposób sformułowania celu F9. Dla dowolnie dużych wspólnych rozmiarów $N=L$ wystarczyłoby znaleźć choć jedną parę $T,b$ spełniającą tę nierówność. Pierwsze $N$ kolumn można ograniczyć do dowolnej mniejszej liczby, a długości otrzymanych przedziałów rosną bez ograniczenia. Implikacja z takich bloków do RH wymaga nadal części 3 ⇒ 1 z VI. Nie udowodniono istnienia potrzebnych par $T,b$ dla rzeczywistych danych DNR.

## Dyskretny argument Rolle’a z VI §3

W [LambdaRolle.lean](LambdaRolle.lean) oznaczamy wartości dodatnie i ujemne dwoma rodzajami znaczników. Pozycje zerowe nie mają znacznika. Predykat $\mathrm{Alt}(P,L,U,b,n)$ oznacza istnienie $n+1$ ściśle uporządkowanych pozycji w $[L,U]$ o naprzemiennych znakach, z pierwszym znakiem $b$. Funkcja `diff` zapisuje znak różnicy w przód na podstawie porównania sąsiadów. Wystarcza przechodnia zupełna relacja porządku z rozstrzygalnym porównaniem.

| Nazwa w przestrzeni Lambda.Rolle | Treść |
|---|---|
| `difference_crossing` | Między wartościami o przeciwnych znakach istnieje krawędź z różnicą o znaku drugiej z nich. |
| `drop_one` | Przy tej własności przejście do różnic skraca listę naprzemiennych wartości o jeden element, zachowując ścisły porządek pozycji. |
| `variation_bound` | Jeżeli po $d$ normalizacjach i różnicowaniach otrzymujemy ciąg o jednym słabym znaku, ciąg początkowy ma co najwyżej $d$ zmian znaku. |
| `alternating_of_mixed` | Z $m$ kolejnych rozłącznych bloków zawierających oba znaki wybieramy $m$ pozycji o naprzemiennych znakach. |
| `mixed_obstruction` | Istnienie $d+2$ takich bloków na zadanym odcinku wyklucza łańcuch redukcji głębokości $d$. |

Dokładna przesłanka `Chain` wymaga na każdym poziomie istnienia ciągu po normalizacji, który zachowuje wszystkie ścisłe znaki wejścia. Znaki jego różnic trafiają do kolejnego poziomu. W zastosowaniu z VI dzieli się kombinację przez wartość bezwzględną pierwszej funkcji o stałym ścisłym znaku. Pozostałe funkcje po różnicowaniu tworzą rodzinę mniejszą o jeden. Wymaga to nadal papierowej tożsamości wyznacznika po dzieleniu i różnicowaniu. Lean sprawdza skutki istnienia takiego łańcucha, a także sprzeczność z blokami o obu znakach. Istnienie łańcucha dla konkretnych danych oraz pojawianie się bloków obu znaków z powodu pary nierzeczywistej to odrębne zadania.

## Odtworzenie i kontrola zależności

Kompilację wykonano lokalnie przy użyciu oficjalnego wydania [Lean 4.22.0](https://github.com/leanprover/lean4/releases/tag/v4.22.0), Linux x86_64, commit `ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05`. Z katalogu zawierającego plik należy uruchomić poniższe polecenia przy aktywnej tej wersji.

```bash
lean --version
lean --deps Lambda.lean
lean -DwarningAsError=true Lambda.lean
lean --deps LambdaRolle.lean
lean -DwarningAsError=true LambdaRolle.lean
```

Każdy z plików importuje wyłącznie `Std`. Polecenie zależności wypisało bezpośrednio `Init.olean` i `Std.olean`. Nie jest potrzebne mathlib ani żaden plik formalizacji R5. Kompilacja zakończyła się z kodem 0. Dla wszystkich dziesięciu wymienionych twierdzeń polecenia `#print axioms` wskazały dokładnie `[propext, Quot.sound]`, dwa standardowe aksjomaty Leana. Kod nie dodaje własnych aksjomatów i nie używa `sorry`, `admit`, `native_decide` ani `Classical.choice`. Przy weryfikacji należy sprawdzić zarówno kompilację, jak i listę aksjomatów.

Formalizacja kończy się na kombinatoryce ciągu znaków. Nie obejmuje definicji analitycznej $\xi$, szeregów, znaków funkcji theta, rozkładu residuów ani tożsamości macierzy z II–VI. Niezależny audyt tych zależności wymaga odrębnych argumentów.
