# Lambda. Sprawdzenia, zależności i granice wyników

26 grudnia 2026 · [plan 63 zadań](README.md) · [artykuł](Lambda_PL.pdf) · [źródło](Lambda_PL.tex)

## Co sprawdzono

Przegląd wewnętrzny obejmuje zależności od położenia zer, kontrolę głównych rachunków analitycznych i powtórzenie testów. Twierdzenia o położeniu skończonego początkowego odcinka zer są zewnętrznymi danymi. Nie przeliczaliśmy całej weryfikacji Platta i Trudgiana. Nie ma jeszcze zewnętrznej recenzji ani formalizacji części analitycznej.

| Tekst | Kontrola | Granica wniosku |
|---|---|---|
| I–VI z IIIb | [Audyt H5](LAMBDA_H5.md) odtwarza argumenty z [wersji 579d057](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/579d05758fc9b8c426e58b168a69ec789d15b744/papers/lambda-theory). | W I §4 dopisano wymóg właściwego znaku na całym odcinku. Doprecyzowano zachowanie w zerze, zakres indeksów w IIIb i argument Rolle’a w IV. |
| VII | [Kontrola warunkowania](AUDYT_VII.md) i 941 małych przypadków z dodatkowymi ustalonymi kształtami. | Wybór odpowiedniej liczby rzeczywistych liter jest istotnym założeniem. |
| VIIb | [Kontrola mostów Browna](AUDYT_VIIb.md) oraz osobne sprawdzenie ograniczeń liczbowych. | Wymagana kolejność końców. Zbieżność dwóch dolnych końców rozpatrujemy w granicy. |
| VIIc | [Rachunek](LAMBDA_VIIc.md) i [test na ułamkach](check_lambda_VIIc.py). Szczegóły poniżej. | Dodatkowe źródła dla argumentu dzeta i szerokości obszaru wolnego od zer. Wielomianowy certyfikat w §3 stanowi część dowodu. |
| VIII, IX | [Kontrola interpolacji, wzrostu na promieniach i postaci normalnej](AUDYT_VIII_IX.md). Osobno wyjaśniono, dlaczego samo $t\downarrow0$ nie wystarcza w kryterium ciągowym. | Audyt dotyczy VIII §§1–4 i IX §§1–4. Dopiski VIII §5 i IX §5 mają własne wyprowadzenia. |
| G1–G7 | [Modele i theta](LAMBDA_G.md) oraz [jądro dualne](LAMBDA_G6.md). | Dowód dla pełnych kolumn nie potrzebuje tabeli 200 zer z G6. |
| G8 | [Wersja, zależności, nazwy twierdzeń](LAMBDA_G8.md). | Kombinatoryka bloków i przejść między znakami. |

## Kontrola progu w VIIc

1. [Platt i Trudgian, twierdzenie 1](https://arxiv.org/pdf/2004.09765#page=2) podają $H=3\,000\,175\,332\,800$ i $P=12\,363\,153\,437\,138$. Wybieramy $P-10$ liter z dodatniej części danych. W VIIc (2) liczba zer do rozważanego punktu jest ściśle większa od $P-11-i$, więc jest co najmniej $P-10-i$. Krotności nie wymagają zmiany argumentu.
2. [Bellotti i Wong, tablica 2](https://arxiv.org/pdf/2412.15470#page=23) dają w trzecim wierszu 2.89916 dla oszacowania argumentu. Używamy słabszej wartości 2.8992. Razem z ich (5.1) daje to oba kierunki VIIc (1). Osobno w starszej nierówności HSW dla VII, VIIb, VIII i G6 podstawiono 9.4925 zgodnie z [przypisem na s. 2](https://arxiv.org/pdf/2412.15470#page=2). Nadal $0.1038\cdot30+0.2573\cdot4+9.4925<14$.
3. [Mossinghoff, Trudgian i Yang, twierdzenie 1.3](https://arxiv.org/pdf/2212.06867#page=3) dotyczy $|\gamma|\ge2$. Dla każdej bliskiej pary symetria daje ograniczenie obu odchyleń od $1/2$. Kontrola $\theta T<0.988$ dotyczy tylko $H<T\le H+50$.
4. Sprawdzono mianowniki po porównaniu drugich momentów i współczynniki Bernsteina dla obu znaków na 250 odcinkach. Cztery pierwsze pary kosztują łącznie najwyżej 0.911, dalsze do $H+50$ mniej niż 0.074, pozostałe mniej niż 0.001. Sumujemy stosunki ujemnej masy do dodatniej przy **ustalonych pozostałych kształtach**. Po parzystości z VIIc §2 margines względem sumy modułów jest większy niż $(1-0.986)/(1+0.986)>0.007$. Obcięcia zawierają początkowe litery i pełne pary. Dodatnia dolna granica pozostaje przy przejściu do granicy.

## Odtworzenie

Z katalogu tej noty uruchomiono 11 skryptów pierwszych dwóch serii w Pythonie 3.12.16 z SymPy 1.14.0. Wszystkie zakończyły się kodem 0. Skrypty wymagają włączonych asercji. Domyślne wykonanie nie potrzebuje sieci. Dla G6 zapisano pełny [wynik dla 199 rzędów](G6_progi.txt). Poniższe polecenia w Bash odtwarzają również porównanie wyniku z tabelą.

```bash
set -e
for f in check_lambda_[GIV]*.py; do
  if [ "$f" != check_lambda_G6.py ]; then
    python -B "$f"
  fi
done
tmp=$(mktemp)
python -B check_lambda_G6.py > "$tmp"
diff -u G6_progi.txt "$tmp"
rm "$tmp"
```

| Plik | Zakres i wynik |
|---|---|
| [I](check_lambda_I.py) | Cztery przedziały dla czwartej pochodnej logarytmu. Dolne granice marginesów po uwzględnieniu błędów to 3,296, 3,896, 2,596 i 1,846. |
| [II](check_lambda_II.py) | Wymierne majoranty norm mniejsze niż 0,95 i 0,99. Osiem wierszy kongruencji i 64 współczynniki modelu Gaussa. |
| [III](check_lambda_III.py) | Rzędy 2–6, stopnie 1, 4, 9, 16, 25. Dodatkowo współczynnik wiodący, orbita, kongruencja i Toda. |
| [IV](check_lambda_IV.py) | Model z remisem dla dowolnej dodatniej częstości oraz model z biegunami wielokrotnymi. Sprawdzono znaki, filtr i przejście od odwrotności do pochodnej logarytmicznej. |
| [V](check_lambda_V.py) | Suma w majorancie dla 1–119 i 2–31, przekształcenie pochodnych dla jednomianów stopni 1–14 oraz iloczyn Tody dla dwóch modeli do rzędu 7. |
| [VI](check_lambda_VI.py) | Cztery iloczyny skończone z parą sprzężoną. Porównanie macierzy dualnych i wyjściowych do rzędu 9. Sprawdzenie filtra na odległych odcinkach w modelach. |
| [VII i VIII](check_lambda_VII.py) | Stałe, kontrola nierówności dla jednej litery na 498 przykładach, węzły i oszacowanie ogona w VIII. |
| [VIIb](check_lambda_VIIb.py) | Obie wysokości i obie granice $n$, sumy błędów oraz 747 przykładów dwuliterowych. |
| [VIIc](check_lambda_VIIc.py) | Nierówności zliczania, drugie momenty, certyfikaty w bazie Bernsteina i ogony. |
| [G](check_lambda_G.py) | Fazy, 68 wyznaczników w modelach, osłabiona oscylacja, przedziały rzeczywiste i zespolone dla pełnej theta. |
| [G6](check_lambda_G6.py) | Całkowite ograniczenia przedziałowe dla $K(1/50)$, progów $W_j(K)$ i $D(n,r)$. Tryb z dodatkowym argumentem porównuje dane z plikiem LMFDB. |

Powtórzono również bloki kodu z raportów [H5](LAMBDA_H5.md) i [VII](AUDYT_VII.md). Otrzymano odpowiednio `H5 OK` i `941`. Dwa pliki Lean 4.22.0 kompilują się bez ostrzeżeń. Dla wszystkich dziesięciu wskazanych twierdzeń raport aksjomatów zwraca jedynie `propext` oraz `Quot.sound`.

```bash
lean -DwarningAsError=true Lambda.lean
lean -DwarningAsError=true LambdaRolle.lean
xelatex -halt-on-error Lambda_PL.tex
xelatex -halt-on-error Lambda_PL.tex
```

Artykuł liczy dziewięć stron. Do składu potrzebne są fonty Latin Modern i pakiety z preambuły. Kompilację wykonano dwukrotnie i sprawdzono układ stron.

## Co pozostaje nierozstrzygnięte

W [VIII](LAMBDA_VIII.md) brakującym krokiem jest niezależne oszacowanie szybkości wzrostu na promieniach przy $v\downarrow0$ albo dodatniej półokreśloności w nieograniczonym wymiarze dla czasów oddzielonych od zera. W [VI](LAMBDA_VI.md) można pracować równoważnie nad rzadkością przejść przez zero w każdej kolumnie. Ani weryfikacja skończona, ani lematy formalne o konsekwencjach tej rzadkości jej nie dowodzą. W [V](LAMBDA_V.md) osobnym zagadnieniem ilościowym są efektywne stałe w oszacowaniu na spirali.

## Dodatek do Lambda X

[Nowa nota](LAMBDA_X.md) powstała po audycie H5. Nie była częścią tamtego przeglądu ani formalizacji Lean. Dwunasty [skrypt](check_lambda_X.py) wymaga dodatkowo python-flint 0.9.0 i mpmath 1.3.0. Uruchomiono go osobno w Pythonie 3.12.16 poleceniem python -B check_lambda_X.py. Wynik i ograniczenia podano w X §9. Przeszedł test orientacji konturu, znaku normalizacji, wyznaczników do rozmiaru 6 i pięciu tożsamości Tody. Obliczenia dla sztucznej pary sprawdzają implementację skali, nie stanowią dowodu wzoru granicznego. Do niezależnego audytu są przede wszystkim jednostajność (6), całkowanie na pionowych bokach oraz oszacowanie ogona Hermite’a po próbkowaniu w §8.

## Dodatek do Lambda XI, XI b i XI c

[Dowód dla bloków](LAMBDA_XI.md) korzysta z X (6), X (9) i rozwinięcia Hermite’a z X §8.2. Osobno wyprowadzono oszacowanie ogona, gdy względny odstęp od granicy częstotliwości maleje. Jutila i Ingham służą wyłącznie do oszacowania liczby strat i ich momentów. [Test skalarny](LAMBDA_XIb.md) wykorzystuje reprezentację Fouriera z VI i niezależnie wyprowadza wersję wzoru jawnego ze stałymi projektu. Jego §§6–7 korzystają z Platta i Trudgiana, z pierwszych zer w G6 oraz zliczania z VII. [Próba stabilności](LAMBDA_XIc.md) używa twierdzenia Conreya o dodatniej proporcji prostych zer na prostej. Zmodyfikowana transformata nie ma założonego iloczynu Eulera.

~~~bash
python -B check_lambda_XI.py
~~~

W Pythonie 3.12.16 z mpmath 1.3.0 [trzynasty skrypt](check_lambda_XI.py) sprawdza na ułamkach stałe z XI b §6, zewnętrzne dane wejściowe przyjmując jak w G6. Pozostałe testy są zmiennoprzecinkowe. Końcowy komunikat to „Lambda XI OK”. Powtórzono również poprzednich 12 skryptów, w tym porównanie wyniku G6 z zapisaną tabelą.

| Sprawdzenie | Wynik lokalny |
|---|---|
| Parzystość szeregu i normalizacja Fouriera | Maksymalna różnica poniżej $3\cdot10^{-43}$ w próbkach. |
| Całkowy wzór XI (4) dla pierwszego rzeczywistego zera | Własny węzeł porównany z pochodną, siedem kolejnych węzłów wygaszonych z błędem poniżej $3\cdot10^{-34}$. Sprawdzono też punkt poza osią. |
| Suma po zerach i niezależny wzór XI b (6) | Cztery argumenty, 24 rzędne, potęgi liczb pierwszych do 8192. Maksymalna różnica dla 32 węzłów na przedział mniejsza niż $4.42\cdot10^{-30}$. |
| Zmiana jądra w XI c | Zachowane współczynniki stopni $0,1,2,3$ w $y=z^2$. Sprawdzono położenie czterech pierwiastków wielomianu korygującego i oba znaki fazy z XI (5) na dodanej czwórce. |
| Sztuczna macierz rozmiaru 12 | Dwie ujemne wartości własne oraz dwie zmiany znaku kolejnych minorów głównych. Kontrola XI (12) dla trzech potęg. |

Weryfikacja skończona nie dowodzi twierdzeń granicznych. Nie było niezależnej recenzji ani formalizacji Lean nowych rozdziałów. Najważniejsze punkty do kontroli to jednoczesne przybliżenie w dwóch normach w XI §3, jednostajność użytych twierdzeń o gęstości zer, zamiana granic w XI b §7 i kolejność wyboru jądra względem liczby momentów w XI c.

## Lambda XII i XII b

[Próg 1 w XII](LAMBDA_XII.md) opiera się na wzorze jawnym XI b. Kontrola odcinka skończonego dodatkowo korzysta z twierdzenia Platta i Trudgiana, z G6 i oszacowania liczby zer w VII. W tej serii ponownie sprawdzono 200 przedziałów wejściowych z [tabelą LMFDB](https://www.lmfdb.org/zeros/zeta/list?N=1&limit=200) i porównano wydruk G6 z zapisaną tabelą. Powtórzono również test XI.

~~~bash
python -B check_lambda_XII.py
python -B check_lambda_XIIb.py
python -B plot_lambda_XII.py
~~~

* [XII](check_lambda_XII.py) używa arytmetyki całkowitej i wymiernej. Sprawdza 152 węzły, 564 liczby pierwsze, współczynnik przejścia między węzłami, stałe ogonów i początkowe nierówności dla rzędnych. Największa obliczona granica górna sumy obciętej wynosi $97297336019761/10^{14}$. Wynik „Lambda XII OK”. Uzasadnienie, dlaczego wystarcza taki zakres obliczeń, jest w XII §§4–5.
* [XII b](check_lambda_XIIb.py) korzysta z mpmath 1.3.0. Na pierwszym rzeczywistym zerze funkcji $A$ sprawdzono wzór (2) wraz z wartością usuwalną. Wartość bezwzględna wybranego mnożnika wyniosła około $3.05\cdot10^{-7}$, na następnych pięciu parach poniżej $6\cdot10^{-43}$. Sprawdzono periodyzację i obie strony (4) dla tej samej skończonej listy liczb pierwszych. W tym teście użyto $q=2$ wyłącznie do sprawdzenia tożsamości analitycznych. Wniosek tensorowy wymaga $q\ge10^6$. Wynik „Lambda XII b OK”. Ten test nie jest certyfikatem przedziałowym ani symulacją zera poza prostą.
* [Wykres](Lambda_XII_suma.png) odtwarza [skrypt](plot_lambda_XII.py) z NumPy 2.3.5 i Matplotlib 3.10.8. Obcięcie do 500 000 jest ilustracyjne.

**Zależność zewnętrzna.** [XII b §5](LAMBDA_XIIb.md) używa źródeł Lean w [openai/math, rewizja 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). Zestawiono treść ArithmeticBound i GainLowerBound z definicjami skali, dopuszczalności, nadmiaru i wag. W §4 wykorzystano metodę losowania reprezentantów z pracy źródłowej, z osobnym argumentem niezależności dla różnych liczb pierwszych. Wniosek dla całej siatki DNR opiera się na obu zewnętrznych twierdzeniach. [Zewnętrzny raport o weryfikacji formalnej](https://mrubinst.github.io/openai-erh-lean-check/) dotyczy oryginalnego projektu. Nie weryfikuje kroków Lambda XII ani XII b. Tutaj nie kompilowano zewnętrznego projektu Lean.

**Do niezależnej kontroli.** Najważniejsze punkty to znak residuum w XII (4), współczynniki w (3) i (7) tego rozdziału, wpływ przechylenia przez $e^v$ w XII b (1) na fazę i normalizację, niezależność po losowaniu cięć na okręgu oraz spełnienie wszystkich przesłanek obu zewnętrznych twierdzeń przez tę samą rodzinę przedziałów.

## Lambda XIII, XIII b i XIII c

Rozdziały można czytać niezależnie od porównania tensorowego z XII b. Uruchomiono w Pythonie 3.12.16 z włączonymi asercjami. Podstawowa kontrola wymaga tylko biblioteki standardowej. Rozszerzenie numeryczne korzysta z mpmath 1.3.0, a wykres z Matplotlib 3.10.8.

~~~bash
python -B check_lambda_XIII.py
python -B check_lambda_XIII.py --numeric
python -B plot_lambda_XIII.py
~~~

| Kontrola | Wynik i ograniczenia |
|---|---|
| [XIII](LAMBDA_XIII.md) | Na ułamkach sprawdzono (6), dzielenie i kongruencję dla modelu z dwoma równymi maksimami w różnych punktach, a także stałe §8. Analityczna kontrola rozdzielenia maksimów oraz nierówności (10) jest w tekście. |
| [XIII b](LAMBDA_XIIIb.md) | Dokładne rozwinięcie odwrotności i niezależna eliminacja w macierzy rozmiaru 20 dają tę samą ujemną wartość dla modelu. Dowód znaków na całej półosi opiera się na (2)–(5) tego rozdziału. |
| [XIII c](LAMBDA_XIIIc.md) | Dokładnie odtworzono autokorelację całkując wielomiany. Sprawdzono cztery nierówności Bernsteina oraz koszty obcięcia i cztery etapy (6). Zapasy przekraczają kolejno 0.1117, 0.0922, 0.0843 i 0.0966. Ułamki potwierdzają oba końce zaokrąglenia progu $r=9\,571\,776\,972\,686$. |
| [Dodatkowe testy](check_lambda_XIII.py) | Przy $a=9$, $2\le l\le8$ porównano rozwinięcie dokładnej funkcji przy $s=9.5$ z 46 momentami theta (116 węzłów Gaussa, osiem składników jądra) oraz z sumą potęg do 50 000. Największe różnice odpowiednio poniżej $3.2\cdot10^{-37}$ i $2.2\cdot10^{-30}$. Sprawdzono (15) przy wspólnym odcięciu do 50 000 i cztery kongruencje z XIII b dla $m=18,p=12,t=0,1.5,9$. Obliczenia zmiennoprzecinkowe służą wyłącznie diagnostyce. |
| [Wykres](Lambda_XIII_DNR.png) | [Skrypt](plot_lambda_XIII.py) pokazuje pełne kolumny VII c i pełne wiersze XIII c. Nie przedstawia zakresów asymptotycznych o nieznanym początku. |

**Do niezależnej kontroli.** W XIII należy sprawdzić w szczególności (7), koszt dwóch różnic i zmianę skali w (14). W XIII b istotne są zmiana wagi w (3) i jednostajność (5). W XIII c trzeba sprawdzić zachowanie znaku przy każdym przejściu między wysokościami, oszacowanie odległych zer, normalizację (4) i faktoryzację minorów z §7. Dane Platta i Trudgiana przyjmujemy ze źródła, a klasyczny wzór jawny w wersji podanej w XIII c stosujemy bez RH. Brakuje niezależnej recenzji i formalizacji tych rozdziałów w Lean.

## Lambda XIV i XIV b

[Wyprowadzenie z formy (15)](LAMBDA_XIV.md) oraz [dwie fazy w wadze arytmetycznej](LAMBDA_XIVb.md) są projektami do recenzji. Z Tempa przeniesiono dobór modułu i fazy. Nie przyjęto asymptotyki deficytu jako twierdzenia o nowej macierzy.

~~~bash
python -B check_lambda_XIV.py
python -B check_lambda_XIV_numeric.py
python -B plot_lambda_XIV.py
~~~

Sprawdzono w Pythonie 3.12.16 z włączonymi asercjami. Wymagania dla kolejnych poleceń to odpowiednio biblioteka standardowa i [plik poprzedniego certyfikatu](check_lambda_XIII.py), mpmath 1.3.0 z tym samym plikiem oraz Matplotlib 3.10.8 z oboma certyfikatami.

| Zakres | Kontrola |
|---|---|
| [Rachunek wymierny](check_lambda_XIV.py) | Odtworzono certyfikat XIII c. Dla XIV b sprawdzono 196 prostokątów dla obu faz i 6 odcinków dla pierwszej harmoniki. Dla obu wartości $L$ nierówności na potęgach 2, 3, 5 i 7 objęły odpowiednio 6, 5, 4 i 4 odcinki. Zapasy w (4) przekraczają 0.1797 i 0.0401. Sprawdzono zaokrąglenie $r$, ograniczenia z XIV (16), stałe §8 i długość bloku z §9. |
| [Kontrola numeryczna](check_lambda_XIV_numeric.py) | Przy $a=10$ dla $2\le l\le7$ porównano pochodne logarytmiczne zeta z sumami do 50 000. Dla wszystkich potęg największa rozbieżność wyniosła mniej niż $5.8\cdot10^{-36}$, dla parzystych mniej niż $1.5\cdot10^{-38}$. Sprawdzono dwa różniczkowania i kongruencję. W modelu z dwiema parami o wspólnym $V=1/160$ w 320 porównaniach od $10^{20}$ wystąpiły dwa wzrosty. Rozbieżność z główną częścią XIV (17) była poniżej $4.1\cdot10^{-16}$. To test lokalnych rozwiązań blisko fazy przewidzianej w dowodzie, bez certyfikowania wszystkich punktów modelu ani zer Riemanna. |
| [Wykres](Lambda_XIV_DNR.png) | [Skrypt](plot_lambda_XIV.py) pokazuje sumę zakresów VII c i XIV b. Prawy panel porównuje granicę wierszy z XIII c, z osią liniową. |

**Granice weryfikacji.** W XIV do niezależnego audytu pozostają w szczególności wybór prawego skrajnego rozwiązania w §5, zniesienie błędów w (17) i stabilność siatki w §10. W XIV b istotne są normalizacja dwóch faz, ogon przy $7Y+0.1$, wkład gammy dla bardzo małych częstości i przedziały dla współczynników sumy po potęgach pierwszych. Nie powtarzano weryfikacji Platta i Trudgiana. Nie ma formalizacji XIV w Lean. Nie wykazano (1) ani istnienia dowolnie długich bloków bez wzrostu.
