# Ogólna teoria regularizacji znaków wyznaczników Hankela przez całkowanie

> **[Stan badań i otwarte zadania](STATUS.md)** · [Co robimy teraz](STATUS.md#kolejnosc) · [Kiedy kończymy](STATUS.md#koniec) · [Punkty 1–8 i porównanie klas](AUDYT_1_8.md)
>
> Poniżej jest plan G00–G11. Przy wznowieniu badań zacznij od strony stanu prac. Po każdym etapie aktualizuj tam wyniki, założenia i następny krok.

**Plan badawczy G00–G11 · 17 grudnia 2026 r.**  
**Status:** program badań, nie ogłoszenie dowodu.  
**Zasada przewodnia:** twierdzenia dowodzimy na najwyższym uzasadnionym poziomie ogólności, a funkcję theta i jej deformacje potęgowe traktujemy jako zastosowania, nie jako ograniczenie teorii.

## 0. Cel i związek z dotychczasowym projektem

Nie budujemy trzech niezależnych teorii Nuttalla, Sry i parametru alfa. Budujemy jedną teorię funkcji, których jądra addytywne po kolejnych całkowaniach uzyskują określone znaki minorów. Chcemy wyjaśnić:

1. kiedy regularizacja w ogóle jest możliwa;
2. ile całkowań potrzeba dla każdego rzędu;
3. jakie są możliwe prawa wzrostu tej liczby;
4. jakie cechy funkcji decydują o współczynniku wiodącym oraz poprawkach;
5. jak otrzymać ścisłe i obliczalne granice, również dla małych rzędów;
6. jak deformacja argumentu zmienia odpowiedzi;
7. kiedy wcześniejsze wyniki dla theta rzeczywiście wynikają z ogólnej teorii.

Punkty odniesienia:

- R5: [końcowe złożenie Lean](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean) i [tożsamość kongruencji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaNormalizationMatrixCongruence.lean).
- Sra i wcześniejsze deformacje: [PR #240](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/240).
- Etap 72 Sry: [źródło projektu dowodu](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f5eb15c6de66b70d23bab79ad8348f6fedf7d246/papers/sra-linear-bound/deficit-72/Sra_etap72.md).

Wyniki asymptotyczne i oszacowania dla rosnących rzędów przejmujemy wyłącznie po sprawdzeniu ich hipotez. Etap 72 pozostaje projektem warunkowym względem wcześniejszych lematów, nie formalnie zamkniętym twierdzeniem. Przed importem dalszych etapów ogólnej teorii alfa należy sporządzić indeks ich dokładnych twierdzeń, dowodów i zależności; niniejszy plan nie deklaruje ponownego audytu tych materiałów.

<a name="g00"></a>

## G00. Definicje, kwantyfikatory i przestrzeń badanych funkcji

Niech $f:[0,\infty)\to(0,\infty)$ będzie ciągła, gładka na $(0,\infty)$ i spełnia warunki całkowalności wszystkich potrzebnych momentów. Jako podstawową klasę roboczą można przyjąć

$$
\int_0^\infty (1+t)^k f(t)\,dt<\infty\qquad(k=0,1,\ldots).
$$

Warunki analityczności, zbieżności szeregów pochodnych lub istnienia przedłużeń zespolonych dodajemy tylko tam, gdzie rzeczywiście są niezbędne. Przypadki funkcji nieujemnych z zerami lub ograniczonym nośnikiem rozpatrujemy w osobnym rozszerzeniu.

Niech

$$
If(t)=\int_t^\infty f(v)\,dv,\qquad
f_m=I^m f,\qquad f_0=f,\qquad
\epsilon_j=(-1)^{j(j-1)/2}.
$$

Definiujemy własność $SR_r(f_m)$ przez nierówności

$$
\epsilon_j\det[f_m(x_i+y_k)]_{i,k=1}^j\geq0
$$

dla każdego $1\leq j\leq r$ i wszystkich ściśle rosnących ciągów $0\leq x_1<\cdots<x_j$, $0\leq y_1<\cdots<y_j$.

Centralny obiekt:

$$
m_f(r)=\inf\{m\in\mathbb N_0:SR_r(f_m)\},\qquad \inf\varnothing=+\infty .
$$

**Kryterium dla funkcji analitycznej we wnętrzu.** Przy $T_j=\epsilon_j\det[f_m^{(i+l)}]_{i,l=0}^{j-1}$ i założeniu, że żaden z $T_j$ dla $j\le r$ nie znika tożsamościowo, [LXVII](ALFA_LXVII.md) dowodzi równoważności $SR_r$ z $T_j>0$ dla $j<r$ i $T_r\ge0$ na otwartej półosi. Nie wymagamy ścisłości w zerze. W §1 jest przykład, dla którego pominięcie ścisłości we wnętrzu daje błędny wynik.

Odróżniamy wersję nieścisłą (dopuszcza wyznaczniki zerowe) od wersji ścisłej. W szczególności nie utożsamiamy naprzemiennej regularności znaków z dodatnią określonością macierzy Hankela.

**Lemat podstawowy do formalizacji.** $m_f(r)$ jest niemalejące względem $r$. Ponadto $SR_r(f_m)$ implikuje $SR_r(f_{m+1})$. Druga własność wynika z kompozycji

$$
f_{m+1}(x+y)=\int_0^\infty {\bf1}_{v\ge x} f_m(v+y)\,dv
$$

i ciągłej tożsamości Cauchy'ego–Bineta: dla uporządkowanych węzłów minory jądra schodkowego są nieujemne (po odjęciu kolejnych wierszy ich wartości to 0 albo 1). Warunki zamiany całek należy zapisać jawnie. Dla $a,b>0$ dokładnie $m_{a f(b\,\cdot)}(r)=m_f(r)$, ponieważ $I^m[a f(b\,\cdot)](t)=ab^{-m}f_m(bt)$. Przesunięcie argumentu daje tylko nierówność $m_{f(\cdot+c)}(r)\le m_f(r)$ dla $c\ge0$. Nie zakładamy niezmienniczości względem mnożenia przez $e^{ct}$ po całkowaniu.

**Kryterium ukończenia G00:** zamrożone definicje, udowodniona monotoniczność, poprawne traktowanie $+\infty$, zera brzegowego, pochodnych jednostronnych i wersji ścisłej.

<a name="g01"></a>

## G01. Modele dokładne i kontrprzykłady

Przed formułowaniem praw uniwersalnych tworzymy zestaw testów rozstrzygających.

| Model | Wynik / zadanie | Znaczenie |
|---|---|---|
| $Ae^{-at}$, $A,a>0$ | $m_f(r)=0$ w wersji nieścisłej; minory wyższych rzędów są zerowe | Degeneracja rzędu jeden |
| $e^{-at^2+bt+c}$, $a>0$ | $m_f(r)=0$ dla wszystkich $r$ | Jądro gaussowskie, ścisły znak |
| $Ae^{ct}e^{-a e^{bt}}$, $a,b,A>0$ | $m_f(r)=0$ dla wszystkich $r$ | Model dominującej części theta |
| $e^{-t}+e^{-2t}$ | $m_f(r)=+\infty$ dla $r\ge2$ | Rzeczywista przeszkoda regularizacji |
| $e^{-t^p}$, $p>0$ | Wyznaczyć klasy zależne od $p$ | Różne skale zanikania |
| $e^{ct}P(e^{bt})e^{-a e^{bt}}$ | [XLIX](ALFA_XLIX.md) dla ustalonego wielomianu dodatniego na rozważanym zakresie | Różnica względem czystego modelu po przeskalowaniu czasu |
| Skończone i nieskończone sumy takich składników | Zbadać wpływ wag, ogona i symetrii | Modele interpolujące między prostym jądrem i theta |

Dla modeli gaussowskiego i podwójnie wykładniczego redukcja do $e^{uv}$ z jedną odwróconą osią daje klasyczną ścisłą regularność znaków jądra wykładniczego; dodatnie czynniki rozdzielne nie zmieniają znaków minorów na poziomie $m=0$. Dołączyć niezależny dowód tej własności lub wskazać precyzyjne twierdzenie literaturowe.

Dla mieszaniny dwóch wykładniczych mamy

$$
f_m(t)=e^{-t}+2^{-m}e^{-2t},\qquad
f_m f_m''-(f_m')^2=2^{-m}e^{-3t}>0.
$$

Wymagany znak rzędu drugiego jest przeciwny. Zlanie węzłów daje więc kontrprzykład dla każdego skończonego $m$.

Wynik ten obala hipotezę o uniwersalnym ograniczeniu $m_f(r)\le2r$ dla dowolnej funkcji. Z kolei model $2\pi^2 e^{9t}e^{-\pi e^{4t}}$ ma $m_f(r)=0$ i jest asymptotycznie równoważny pełnej theta. Sama asymptotyka wartości funkcji w nieskończoności nie może zatem wyznaczać współczynnika wzrostu $m_f(r)$, jeśli zgłoszone prawo dla theta zostanie potwierdzone.

**Kryterium ukończenia G01:** ścisłe dowody modeli kontrolnych, lista hipotez obalonych przez kontrprzykłady i test regresji stosowany w każdym następnym etapie.

<a name="g02"></a>

## G02. Ogólna kompaktyfikacja przez kongruencję

Dla $t>0$ definiujemy

$$
H_r[f](t)=[f^{(i+j)}(t)]_{i,j=0}^{r-1},\qquad W_r[f](t)=\det H_r[f](t).
$$

Oddzielić konieczność znaków po zlaniu węzłów od warunków wystarczających dla wszystkich rozdzielonych węzłów. Ścisłe lokalne kryterium należy oprzeć na dokładnie sformułowanym twierdzeniu o regularności znaków lub układach Czebyszewa, łącznie z przypadkami brzegowymi; nie zakładać odwrotnej implikacji dla samych nieścisłych znaków.

**Konstrukcja niezależna od theta.** Przy $\ell=\log f$, $\ell''(t)<0$, $h=(-\ell''(t))^{-1/2}$ wprowadzamy lokalne jądro

$$
K_t(u,v)=\frac{f(t+h(u+v))}{f(t)}
\exp\left(-h\ell'(t)(u+v)+\frac{u^2+v^2}{2}\right).
$$

Macierz współczynników mieszanych $A_r(t)=[\partial_u^i\partial_v^jK_t(0,0)/(i!j!)]$ ma dokładną postać $f(t)^{-1}T H_r T^{\mathsf T}$ z dolnotrójkątną macierzą $T$ o przekątnej $h^i/i!$. Stąd

$$
\det A_r(t)=
\frac{h^{r(r-1)}}{f(t)^r\prod_{i=0}^{r-1}(i!)^2}\,W_r[f](t).
$$

Jeżeli dla ustalonego $r$ i $3\le k\le2r-2$ zachodzi

$$
\frac{\ell^{(k)}(t)}{(-\ell''(t))^{k/2}}\longrightarrow0,
$$

to mieszane współczynniki potrzebnych rzędów jądra dążą do współczynników $e^{-uv}$, a więc

$$
A_r(t)\longrightarrow
\operatorname{diag}\left(1,-1,\frac1{2!},\ldots,\frac{(-1)^{r-1}}{(r-1)!}\right).
$$

Jest to argument o skończonych jetach, a nie automatycznie o jednostajnej zbieżności jądra w zespolonym otoczeniu. Daje asymptotyczny znak dla ustalonego rzędu, nie dla wszystkich rzędów jednocześnie.

Cele ilościowe:

- wyprowadzić jawną macierz błędów ze znormalizowanych pochodnych logarytmu, najlepiej w normie po dalszej skalującej kongruencji do przekątnej o modułach 1;
- uzyskać zależność progu ogona od $r,m$ oraz parametrów funkcji;
- rozdzielić granicę $t\to\infty$ przy ustalonym $r,m$ od jednoczesnych granic $r,m\to\infty$;
- znaleźć analogiczne modele dla dodatniej lub zanikającej krzywizny oraz zdegenerowanych granic;
- przejść od półosi do skończonego parametru, np. $x=(1+t)^{-1}$ lub naturalnej skali danej funkcji. W theta odzyskać $x=1/\sqrt{\pi e^{4t}}$ i granicę R5.

**Kryterium ukończenia G02:** ogólna tożsamość znakowa, twierdzenie graniczne, jawny certyfikat perturbacyjny oraz udokumentowany obszar jego jednostajności. Porównać zakres z klasyczną asymptotyką wyznaczników Hankela (m.in. pracami Granaty); nie przypisywać sobie znanych wyników.

<a name="g03"></a>

## G03. Uniwersalna reprezentacja momentowa i mechanizm całkowania

To jest pierwszy właściwy kierunek dowodowy po G00–G02. Dla $m\ge1$ mamy dokładnie

$$
f_m(t)=\frac1{(m-1)!}\int_0^\infty u^{m-1}f(t+u)\,du.
$$

Dla $m\ge2r-1$ definiujemy rozkład prawdopodobieństwa

$$
d\mu_{m,t}(u)=\frac{u^{m-1}f(t+u)}{(m-1)!\,f_m(t)}\,du,\qquad u>0.
$$

Wtedy, dla $0\le i,j<r$,

$$
\frac{f_{m-i-j}(t)}{f_m(t)}=
(m-1)_{\underline{i+j}}\int u^{-(i+j)}\,d\mu_{m,t}(u),
$$

gdzie $(m-1)_{\underline{k}}=(m-1)(m-2)\cdots(m-k)$. Znaki $(-1)^{i+j}$ z różniczkowania można usunąć kongruencją diagonalną.

**Pierwsze dokładne kryterium dla rzędu 2.** Dla $m\ge3$ i $Z=1/u$ warunek $f_m f_m''-(f_m')^2<0$ jest równoważny

$$
(m-2)\operatorname{Var}_{\mu_{m,t}}(Z)
< (\mathbb E_{\mu_{m,t}}Z)^2.
$$

Dowód: porównać $(m-1)(m-2)\mathbb E Z^2$ z $(m-1)^2(\mathbb E Z)^2$. Dla znaku nieścisłego zamienić $<$ na $\le$.

To pokazuje, że już drugi rząd zależy od koncentracji masy całkowej, a nie od samego tempa zanikania funkcji. Nie wolno jednak przenosić tej pojedynczej nierówności na wszystkie rzędy.

Cele:

- wyprowadzić analogiczne warunki wyższych rzędów za pomocą wielomianów ortogonalnych, iloczynów opadających i momentów;
- zbudować właściwą reprezentację Andréiefa tam, gdzie istnieje, kontrolując dokładnie znaki i czynniki silniowe;
- wyprowadzić rekurencje Desnanota–Jacobiego/Tody dla rzeczywistych macierzy wraz z poprawnymi indeksami $m,r$;
- skonstruować faktoryzację Laxa lub trójdiagonalną jako narzędzie, nie jako założenie o dodatniości;
- osobno rozpatrzyć poziomy $m<2r-1$, w których wchodzą pochodne jądra, oraz przejście przez $m=2r-2$;
- oddzielić tożsamości algebraiczne od nierówności analitycznych wymagających kontroli masy, ogona i brzegów.

**Kryterium ukończenia G03:** tożsamości sprawdzone symbolicznie dla małych rzędów, dowody ogólne oraz co najmniej jedno użyteczne, niekołowe kryterium znaków zależne od właściwości funkcji.

<a name="g04"></a>

## G04. Istnienie skończonej regularizacji

Główne pytanie: dla jakich warunków na $f$ zachodzi

$$
\forall r\in\mathbb N\;\exists m<\infty:\ SR_r(f_m)?
$$

Nie postulować, że sama dodatniość, gładkość, szybki zanik czy ogon log-wklęsły wystarczają.

Program:

1. ustalić warunki konieczne wynikające z rzędu 2, pochodnych logarytmicznych, momentów i transformacji;
2. znaleźć warunki wystarczające dla ustalonego rzędu $r$, wykorzystując reprezentację z G03;
3. wykazać jednostajność względem całej półosi $t\ge0$, z osobnym dowodem blisko $t=0$;
4. określić stabilność tych warunków pod małymi perturbacjami, zmianami wag i deformacją argumentu;
5. jeśli kryterium nie działa, znaleźć kontrprzykład albo wyraźnie wskazać brakujący lemat.

Testować zarówno funkcje log-wklęsłe, jak i log-wypukłe, jednomodalne i wielomodalne, mieszaniny oraz modele analityczne. Nie wymuszać całkowitej klasyfikacji, jeżeli naturalne są tylko rodziny warunków wystarczających.

**Kryterium ukończenia G04:** co najmniej jedna nietrywialna szeroka klasa o udowodnionej skończonej regularizacji, konkretna klasa nieregularyzowalna oraz jasna mapa zakresów pozostałych otwartych.

<a name="g05"></a>

## G05. Klasyfikacja prawa wzrostu $m_f(r)$

Dla każdej klasy zbadać

$$
\underline C_f=\liminf_{r\to\infty}\frac{m_f(r)}r,\qquad
\overline C_f=\limsup_{r\to\infty}\frac{m_f(r)}r.
$$

Najpierw szukać ograniczeń, dopiero potem równości i istnienia granicy.

| Typ | Cel klasyfikacyjny |
|---|---|
| Naturalna stabilność | $m_f(r)=0$ lub ograniczone |
| Wzrost subliniowy | $m_f(r)\to\infty$, $m_f(r)/r\to0$ |
| Wzrost liniowy | $m_f(r)/r\to C_f\in(0,\infty)$ |
| Wzrost ponadliniowy | $m_f(r)<\infty$ dla każdego $r$, lecz $m_f(r)/r\to\infty$ |
| Brak granicy | $\underline C_f<\overline C_f$ |
| Nieregularyzowalność | $m_f(r)=\infty$ dla pewnego rzędu |

To lista możliwości, nie teza, że wszystkie są realizowane w każdej klasie. Każdy postulowany reżim musi dostać przykład albo dowód niemożliwości.

Główny kandydat na metodę: przy $m\asymp r$ analizować miary z G03 metodą siodła, uzyskać graniczny model operatora/trójdiagonalnej macierzy oraz osłony jednostajne względem $t$ i rzędów do $r$. Górną granicę udowadniać przez ochronę znaków, dolną przez konstrukcję świadka naruszenia.

**Cel specjalny:** zidentyfikować hipotezy $H(f)$, pod którymi można wykazać $C_f=2$, i sprawdzić, czy nie obejmują kontrprzykładów z G01. Liczby 2 nie traktować jako założenia.

**Nowe klasy do audytu.** Dla pojedynczej wagi [XXXII](ALFA_XXXII.md) łączy niezależne granice z obu stron przy całkowitym $k\ge2$. [XXXIV](ALFA_XXXIV.md) i [XXXV](ALFA_XXXV.md) łączą dodatniość przed rozmiarem $m/2$ z przeszkodą w zerze dla funkcji mających niecałkowity wyraz w rozwinięciu. [Tabela w G07](#g07) rozdziela zakresy i dokładność wyników.

**Kryterium ukończenia G05:** dla przynajmniej jednej nietrywialnej klasy uzyskać zgodne ograniczenia dolne i górne, z rozdzieleniem wyników warunkowych od bezwarunkowych.

<a name="g06"></a>

## G06. Klasa theta-podobna, deformacje ogólne i dowolne alfa

Klasa docelowa do pierwszego zastosowania:

$$
F(u)=e^{cu}\sum_{j\ge1}P_j(e^{bu})e^{-a_j e^{bu}},
\qquad f_{F,\alpha}(t)=F(t^\alpha),\quad \alpha>0.
$$

Punktem wyjścia są $b>0$, rzeczywiste $c$, dodatnie $a_j$ oraz rzeczywiste wielomiany $P_j$. W przypadku nieskończonych szeregów wymagamy jawnych warunków zbieżności; dodatniość $F$ na półosi, całkowalność i ewentualne przedłużenie zespolone są osobnymi hipotezami. Nie wszystkie wybory parametrów są dopuszczalne.

Theta jest szczególnym przypadkiem:

$$
b=4,\quad c=1,\quad a_j=\pi j^2,\quad P_j(Y)=a_jY(2a_jY-3).
$$

Badać kolejno:

- jeden składnik i zmiana wielomianu;
- dwa składniki o swobodnych parametrach i wagach;
- skończone sumy;
- nieskończony ogon z jawnie kontrolowaną zbieżnością;
- symetrie i zanikanie nieparzystych pochodnych;
- całą theta jako przypadek końcowy.

Deformacja $t^\alpha$ nie jest warunkiem definicyjnym teorii, tylko rodziną testową. Równolegle dopuścić inne rosnące deformacje $t\mapsto\varphi(t)$, ale dopiero po ustaleniu warunków na ich pochodne, zachowanie przy zerze i w nieskończoności.

Dokładna zmiana zmiennej dla $m\ge1$:

$$
I^m[f_{F,\alpha}](t)=\frac1{\alpha(m-1)!}
\int_{t^\alpha}^{\infty}
(v^{1/\alpha}-t)^{m-1}v^{1/\alpha-1}F(v)\,dv.
$$

W szczególności dla $t=0$:

$$
I^m[f_{F,\alpha}](0)=
\frac1{\alpha\Gamma(m)}
\int_0^\infty v^{m/\alpha-1}F(v)\,dv.
$$

To naturalny pomost między momentami Mellina, zmianą geometrii oraz regularizacją. Nie zastępuje jednak oszacowań jednostajnych dla $t>0$.

Plan parametrów:

| Reżim | Obowiązkowy test |
|---|---|
| $0<\alpha<1/2$ | Brzeg, rozciąganie ogona, możliwy duży koszt przy małym $\alpha$ |
| $\alpha=1/2$ | Sra: odzyskać wcześniejsze twierdzenia |
| $1/2<\alpha<1$ | Przejście między reżimami |
| $\alpha=1$ | Nuttall: zgodność z R5 i wcześniejszymi ograniczeniami |
| $\alpha>1$ | Spłaszczanie w zerze, zmiana krzywizny, odrębne osłony |
| $\alpha\to0^+,\ \alpha\to\infty$ | Granice osobliwe i zależność progów |
| $\alpha=\alpha(r)$ | Reżim podwójnego skalowania |

Nie wolno wnioskować z twierdzenia dla każdego ustalonego $\alpha$, że progi są jednostajne na całym $(0,\infty)$. Najpierw jednostajność na zwartych przedziałach parametrów, potem reżimy osobliwe.

**Wyniki do audytu przy ustalonym $k=\alpha>1$.** [XXV §1](ALFA_XXV.md) określa podklasę z co najmniej dwoma składnikami, kontrolą zbieżności, dodatnimi współczynnikami wiodącymi dwóch pierwszych wielomianów, dodatniością sumy i analitycznością w zerze. [XXVI](ALFA_XXVI.md) traktuje osobno jeden składnik przy całkowitym $k\ge2$. Warunek przy zerze rozróżnia pełną theta i jej parę przy $k=3/2,5/2,\ldots$. Dla całkowitego $k\ge2$ obie należą do klasy XXV.

**Dolna granica dla skończonych sum.** [XXVII](ALFA_XXVII.md) i [XXVIII](ALFA_XXVIII.md) dają metodę przez zmiany znaku, niezależną od oszacowania górnego. [XXIX](ALFA_XXIX.md) rozszerza ją na każdy ustalony $k>0$ z wyjątkiem 1 i skończoną liczbę niezerowych składników o różnych parametrach zaniku, przy dodatniości sumy. Wynik wynosi $m_f(r)\ge r-O_f(r/\log\log r)$. Wykorzystuje analityczność na wnętrzu półosi. Dla niecałkowitych potęg używa dodatkowo zmiany wartości po obejściu zera. Nie przenosimy tej metody na nieskończony szereg theta.

**Potęgi niecałkowite.** [XXXIII](ALFA_XXXIII.md) i [XXXIV](ALFA_XXXIV.md) dają mocniejszy projekt dowodu $m_f(r)=2r+O_f(r/\log r)$ dla skończonych sum przy każdym ustalonym niecałkowitym $k>0$. Kluczowy jest pierwszy wyraz niecałkowity przy zerze. [XXXV](ALFA_XXXV.md) przenosi wynik na szeregi spełniające tamtejsze osłony i (35.2), w szczególności na pełną theta dla $2k\notin\mathbb Z$. Gdy $2k$ jest całkowite, parzystość usuwa tę przesłankę dla pełnej theta.

**Kryterium ukończenia G06:** wykazać, a nie założyć, które podklasy spełniają hipotezy G04–G05; odtworzyć wyniki theta przez podstawienie; oddzielić stałe zależne od funkcji od stałych uniwersalnych.

<a name="g07"></a>

## G07. Dokładna teoria deficytu i wyrazy niższego rzędu

Jeżeli G05 daje $C_f\in(0,\infty)$, definiujemy

$$
\Delta_f(r)=C_f r-m_f(r).
$$

Deficyt może mieć dowolny znak. Dla $C_f=2$ odzyskujemy dotychczasową definicję. Nie narzucać z góry tej samej skali poprawki dla wszystkich funkcji.

Badamy w kolejności:

1. znak deficytu oraz jego rząd wielkości;
2. dolne i górne oszacowanie w tej samej skali;
3. istnienie i wartość stałej wiodącej;
4. równanie modelowe dla kolejnych wyrazów;
5. jawne oszacowania reszt dla rzeczywistego minimum, a nie wyłącznie dla modelu ciągłego;
6. możliwe zmiany skali przy przejściu między klasami funkcji i reżimami parametrów.

**Pełna theta przy $k=3/2,5/2,\ldots$**. Dla tej podklasy powstał [projekt dowodu XXI.1](ALFA_XXI.md). Próg $X$ z [XVIII](ALFA_XVIII.md) lokalizuje całkowite minimum z błędem $O_k(1)$. Główny wyraz deficytu wynosi $(2+\pi(k-1))r/(k\log r)$. [XXII](ALFA_XXII.md) opisuje osobno błąd testu przy zerze. [Zależności i punkty audytu](STATUS.md#audyt) obejmują oszacowania rzeczywistej miary w [XIX](ALFA_XIX.md) i macierzy w [XX](ALFA_XX.md). To wynik do niezależnego sprawdzenia dla ustalonego wykładnika. Dodatkowe kontrole obu zastosowań XX.2 i wyboru stałych zawierają [XXIII](ALFA_XXIII.md) i [XXIV](ALFA_XXIV.md).

**CLXXXVI–CXCVIII · stan A–C.** A i B pozostają projektami dowodów zależnymi od analizy macierzowej i konturowej. Wyniki C poniżej mają osobne dowody.

**A. Profil po kasowaniu.** [CLXXXVI](ALFA_CLXXXVI.md)–[CLXXXVIII](ALFA_CLXXXVIII.md) obejmują trwały styk dodatniego brzegu z wnętrzem przy (176.1). [CLXXXIX](ALFA_CLXXXIX.md) daje drugi dowód dla (91.5), a [CXCIII](ALFA_CXCIII.md) rozszerza (103.2) do liczności $n(X)=o(X)$ bez założeń o odstępach. W tej klasie projekt daje $E_r=M_{\rm bl}(r)+o(1)$ dla nieskończonych szeregów z XXXV i $0<k<1/2$. Kontrola dla theta odtwarza współczynnik z LIV.

**B. Druga poprawka.** [CXC](ALFA_CXC.md)–[CXCII](ALFA_CXCII.md) dają (192.1) przy (91.5), (190.1) i $k_c\le k<1/2$. W (185.1) wolno dojść do $\gamma=1$ włącznie. Dla obu znaków liczy się koszt grupy po kasowaniu. Przykład CXCII §3 pokazuje błąd pomijania tego kosztu. To wynik asymptotyczny.

**C. Minimum całkowite.** [CXCIV](ALFA_CXCIV.md)–[CXCV](ALFA_CXCV.md) rozstrzygają zera dla wymiernych danych w dwóch klasach, na poziomach zachowujących wskazaną postać. [CXCVI](ALFA_CXCVI.md) daje (196.2) i test brzegu przy jednej zmianie znaku. [CXCVII](ALFA_CXCVII.md) dowodzi, że dla każdego $r\ge2$ i $M\ge0$ istnieje funkcja z jedną wagą i wielomianem liniowym, z minimami 0 dla niższych rzędów oraz $M$ dla rzędu $r$. [CXCVIII](ALFA_CXCVIII.md) zawiera 11 certyfikatów, w tym $m_f(2)=20$ dla konkretnego jądra. To wyklucza wspólne ograniczenie górne zależne tylko od rzędu i parametrów wymienionych w CXCVII.

**CLXIX–CLXXXV · wcześniejsze wyniki.** Wyniki asymptotyczne w A i B są projektami dowodów zależnymi od analizy macierzy i konturów. Certyfikat (183.1) w C jest od nich niezależny.

**A. Kasowanie w blokach.** [CLXXVI](ALFA_CLXXVI.md) mierzy momenty całego bloku, z uwzględnieniem znaków. [CLXXVII](ALFA_CLXXVII.md) daje (177.1) przy (176.1). W [CLXXVIII](ALFA_CLXXVIII.md) jedna lista wag i modułów pozwala uzyskać wszystkie granice z przedziału $[0,\mathcal C(k)]$ na wspólnym podciągu. Na dodatnim brzegu [CLXXIX](ALFA_CLXXIX.md) pozostawia przypadek trwałego styku z całym łukiem.

**B. Konkurencja wag.** [CLXIX](ALFA_CLXIX.md)–[CLXXI](ALFA_CLXXI.md) usuwają (168.1) i uwzględniają remis. [CLXXII](ALFA_CLXXII.md)–[CLXXV](ALFA_CLXXV.md) obejmują również $\lambda_r\to\infty$. W (175.1) mamy jeden wzór dla wszystkich rzędów w sensie asymptotycznym. [CLXXXIV](ALFA_CLXXXIV.md)–[CLXXXV](ALFA_CLXXXV.md) dopuszczają dodatnie współczynniki z (185.1) przy (91.5) i $k_c\le k<1/2$. Wzór nie gwarantuje dokładnego zaokrąglenia.

**C. Dokładne minimum.** [CLXXX](ALFA_CLXXX.md) odcina ogon dla ustalonych $r,m$ w sumach skończonych z $0<k\le1$. [CLXXXI](ALFA_CLXXXI.md) sprowadza znak do skończonej listy dokładnych porównań. [CLXXXII](ALFA_CLXXXII.md) wyklucza uniwersalny algorytm na samych przybliżeniach dowolnych obliczalnych współczynników. [CLXXXIII](ALFA_CLXXXIII.md) certyfikuje próg $1.65956<c_*<1.65958$ i minima 1 oraz 0 dla dwóch wag przy $k=1/3,r=2$.

**Następny krok.** W A zbadać liczności poza (176.1) oraz przypadek zerowego profilu bez (35.2) poza (193.1). W B wyznaczyć poprawkę przy większych kosztach grup i przy wielomianach z XXXV. W C pozostają dokładne równości dla ogólnych momentów wymiernych danych z CLXXXI oraz efektywny próg rzędu w CLXII. Audyt rozpocząć od XX.2, XXIII i (101.2), następnie sprawdzić (188.2), (190.2), (191.2) i przejście do (192.1).

**CLVI–CLXVIII · A–C.** Projekty dowodów zależne od analizy macierzy i konturów. Ustalono granice trzech uproszczeń.

**A. Kasowanie.** [CLIX](ALFA_CLIX.md) daje dwie dodatnie funkcje z tymi samymi wagami i modułami współczynników oraz różnymi granicami na podciągu. W (155.1) dowolne $O(r/T)$ zamiast $o(r/T)$ nie wystarcza.

**B. Tani ogon.** [CLVI](ALFA_CLVI.md)–[CLVIII](ALFA_CLVIII.md) obejmują każde stałe $b>0$ z przykładu CLII. [CLXIII](ALFA_CLXIII.md)–[CLXVIII](ALFA_CLXVIII.md) dają (167.1) dla izolowanej wagi przy każdym ustalonym $0<\lambda<\infty$ i (168.2) dla wielu dodatnich wag, powyżej $1/2$ przy (168.1). W części warstwy błąd pełnego profilu ma rząd $1/W^2$, większy od $W/T$, gdzie $T=\log r$, $W=\log T$. Pierwotne (119.1) zachowuje swoje założenia.

**C. Minimum.** [CLX](ALFA_CLX.md)–[CLXI](ALFA_CLXI.md) pokazują konieczność wyjścia poza znaki w zerze także dla dwóch wag przy ruchomym $k$. [CLXII](ALFA_CLXII.md) przy zejściu w (50.1) ogranicza test niższych rozmiarów do pochodnych rzędów 0–5, a dla ostatniego daje najwyżej cztery końcowe porównania w minimach wewnętrznych po sprawdzeniu modelu.

**CXLVIII–CLV · postęp A–C.** Wyniki asymptotyczne są projektami dowodów. Pozostaje niezależna weryfikacja XX.2, XXIII i zależnych oszacowań konturowych.

**A. Profil.** [CXLVIII](ALFA_CXLVIII.md) ogranicza liczbę maksimów do dwóch w prawie każdym małym czasie. [CXLIX](ALFA_CXLIX.md) i [CL](ALFA_CL.md) pozwalają uzyskać oba znaki przy remisie. [CLI](ALFA_CLI.md) usuwa założenie o jednym maksimum przy $c>B_k$. [CLV](ALFA_CLV.md) zastępuje liczność i izolację wspólną osłoną (155.1).

**B. Tempo.** [CLII](ALFA_CLII.md) daje (119.1) przy (152.1), także dla części ogonów z $D_i=0$. Przy dominującym skoku działa test (142.1) z profilem zatrzymanych grup.

**C. Minimum.** [CLIII](ALFA_CLIII.md) daje dokładne kryterium zejścia o poziom przy znanym $SR_r$ wyżej. W pasie (50.1) przy założeniach CXIV tylko rozmiar $r$ wymaga szukania punktów wewnętrznych. [CLIV](ALFA_CLIV.md) pokazuje, dlaczego w ogólnej klasie analitycznej sam brzeg może zawieść.

**Porównanie klas G06.** Projekty dowodów [XXV](ALFA_XXV.md)–[CXCVIII](ALFA_CXCVIII.md) wskazują następujące skale przy ustalonych lub wskazanych zmiennych parametrach. Każdy wiersz wymaga warunków z podanej notatki. [Zestawienie i zależności](AUDYT_1_8.md) podaje wspólny wzór A, warunkowe porównanie B i granicę C przy ruchomym wykładniku.

| Funkcja lub zmiana | Wynik do audytu |
|---|---|
| $f(t)=\exp(-\exp(t^k))$, $k=1$ | $m_f(r)=0$ dla każdego $r$ przez [G01](#g01). |
| $k=1$, czynnik liniowy $x-\beta$ przy $x=ae^t$ | [XLII (42.11)](ALFA_XLII.md) daje 0, ostatecznie 1 albo $r/2+O_f(r/\log r)$. Przy $0<\beta<c$ mamy dokładny test (42.9). Wielomiany z (42.8) mają koszt 0. |
| $k=1$, $f(t)=P(ae^t)\exp(ct-ae^t)$, ustalony wielomian rzeczywisty dodatni na $[a,\infty)$ | [XLIX](ALFA_XLIX.md) daje ostatecznie stały koszt lub $m_f=\mu+O_F(1)$ z $\mu\sim r/2$. Decydują węzły wielomianu operatora, w tym ich krotności. |
| $k=1$, jeden prosty ruchomy węzeł i pozostałe wyjątkowe jak w [LI](ALFA_LI.md) | Przy $\log\lvert\xi\rvert\sim-\sigma r\log r$, $\sigma>0$, współczynnik to $\max(0,(1-\sigma)/2)$ dla $c\ne-N_s$. Dla $c=-N_s$ i $1/\sigma$ niecałkowitego koszt wynosi ostatecznie $\lfloor1/\sigma\rfloor$. |
| $k=1$, zwarte rodziny monicznych wielomianów stałego stopnia z CX | [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md) dają próg z reszty (110.1) i błąd $O(1)$ także przy dowolnie szybkich zderzeniach. |
| Jeden składnik z XL.1 i całkowite $k\ge2$ | $C_f=1$ przez [XXXII (32.1)](ALFA_XXXII.md). [LXIII](ALFA_LXIII.md)–[LXV](ALFA_LXV.md) dają projekt $m_f=r-r/(k\log r)+(H_k/(2k)+o(1))r/(\log r\,\log\log r)$ i (65.3). $H_k=8\log2$ dla parzystych $k$, $H_k=J(\pi/k)$ dla nieparzystych. [LXVI](ALFA_LXVI.md) uściśla rozwinięcie. |
| Wybór minimum w XL.1 | Po [audycie wewnętrznym LXVIII](ALFA_LXVIII.md)–[LXX](ALFA_LXX.md) projekty [LXXI](ALFA_LXXI.md) i [LXXIV](ALFA_LXXIV.md) dają wybór pary sąsiednich poziomów z danych w zerze i testy wypukłe dla dostatecznie dużego rzędu. [LXXII](ALFA_LXXII.md) opisuje częstości przyrostów, [LXXIII](ALFA_LXXIII.md) różnice minimów przy zmianie amplitudy. |
| Szczególny przypadek $f(t)=e^{-e^{t^2}}$ | [LVI](ALFA_LVI.md)–[LVIII](ALFA_LVIII.md) dają projekt (58.1) z oszczędnością $\sim r/(2\log r)$ i kolejnym współczynnikiem $2\log2$ w minimum. [LIX](ALFA_LIX.md) podaje dokładniejsze równanie. Audyt pozostaje otwarty. |
| Skończona suma z [XXXIV](ALFA_XXXIV.md), niecałkowite $k>0$ | $C_f=2$. [XLI (41.1)](ALFA_XLI.md) daje $m_f(r)-2r\sim(2/k)r/(\log r\,\log\log r)$ dla jednej wagi lub $k\ge 1-2/\pi$. Przy co najmniej dwóch wagach i mniejszym $k$ nadwyżka jest równoważna $(\pi(1-k)-2)r/(k\log r)$. |
| Ustalona suma skończona z co najmniej dwiema wagami, zmienne $k$ blisko $k_c=1-2/\pi$ | [XLVII](ALFA_XLVII.md) daje $m_{f_k}=\max(X_b,X_J)+O_F(1)$. Próg skoku i próg ostatniej wagi przecinają się w punkcie (47.7). Przy (50.1) [L](ALFA_L.md) podaje regułę zaokrąglenia z wyjątkami i test (50.4). [CXIII](ALFA_CXIII.md)–[CXIV](ALFA_CXIV.md) dają kryterium (114.1) także w pasie tego testu. |
| Pełna theta, $2k\notin\mathbb Z$, $k>0$ | $C_f=2$, $m_f(r)=2r+O_k(r/\log r)$ przez [XXXV](ALFA_XXXV.md). Przy $0<k<1/2$ projekt [LII](ALFA_LII.md)–[LIV](ALFA_LIV.md) dodaje do [XLIV](ALFA_XLIV.md) dolną granicę i daje $m_f(r)-2r\sim(2\mathcal C(k)/k)r/\log r$. Dla ćwiartki współczynnik jest w $(2.140416,2.140424)$. |
| Szereg z XXXV, $0<k<1/2$, warunek (61.1) dla wszystkich dużych indeksów | [LX](ALFA_LX.md)–[LXII](ALFA_LXII.md) dają projekt kryterium dla $u_j=\log(a_j/a_1)$. Przy $u_{j+1}/u_j\to1$ nadwyżka ma współczynnik jak dla pełnej theta. W przeciwnym razie współczynnik w skali $r/\log r$ nie ma granicy. Dowód konieczności nie wymaga (61.1). |
| Pary wag przy $0<k<1/2$ | [LXXV](ALFA_LXXV.md) dopuszcza dowolnie bliskie pary zgodnych jednomianów tego samego stopnia pod warunkiem oddzielenia od innych wag i osłony współczynnika. [LXXVI](ALFA_LXXVI.md) wyznacza próg kasowania w (76.1). [LXXXIII](ALFA_LXXXIII.md) wyznacza w projekcie stałą także po przekroczeniu progu i nową skalę po jej zaniku. |
| Wąskie grupy wag przy $0<k<1/2$ | [LXXVII](ALFA_LXXVII.md)–[LXXXII](ALFA_LXXXII.md) opisują wpływ rozkładu środków i kasowania wewnątrz grup na minimum. (82.3) jest kryterium istnienia granicy przy $C_*>B_k$. [LXXXIV](ALFA_LXXXIV.md) i [LXXXV](ALFA_LXXXV.md) podają przykłady rosnących grup i osobne rozszerzenie dla gęstszych środków. |
| Dokładność dla szeregów | Przy zapasie nad $B_k$ i w klasie [LXXXVI](ALFA_LXXXVI.md) próg z dokładnych działań daje błąd $O(r^{1-\delta})$. Dla par z (76.1) z dodatnią granicą [LXXXVII](ALFA_LXXXVII.md)–[LXXXVIII](ALFA_LXXXVIII.md) podają rozwinięcie przez wyrazy rzędu $r/\log^2 r$. |
| Dodatni brzeg i dowolnie bliskie wagi przy (91.5) | [LXXXIX](ALFA_LXXXIX.md)–[XCIII](ALFA_XCIII.md) obejmują $M(r)\to B_k>0$. [XCIX](ALFA_XCIX.md) podaje stały podział wag i kryterium granicy w dwóch klasach, bez dodatkowego założenia (35.2) do samej klasyfikacji. |
| Gęste środki i regularny koszt | [XCIV](ALFA_XCIV.md)–[XCVI](ALFA_XCVI.md) dają (96.2) przez uśrednianie faz. [XCVII](ALFA_XCVII.md)–[XCVIII](ALFA_XCVIII.md) obejmują przypadek graniczny dla (97.1) z okresowymi współczynnikami. |
| Brak okresowości przy granicznej gęstości | [CVII](ALFA_CVII.md)–[CVIII](ALFA_CVIII.md) dają projekt (108.1) dla (107.1) m.in. z dowolnymi znakami $\pm1$. Potrzebne są $s=1/\Gamma<\sigma_k$ i $R_k(s)>0$. [CIX](ALFA_CIX.md) dopuszcza też zmienną siatkę i koszt $n\ell(\log n)$ bez granicy ilorazu kosztu przez $n$, przy warunkach (109.1) oraz jednym z dwóch warunków na mnożniki. |
| Siatka CIX z (121.1), w tym (116.1) bez (116.3) | [CXXI](ALFA_CXXI.md)–[CXXVI](ALFA_CXXVI.md) dają pełną granicę (121.2) przy $0<s<\sigma_k$ i $R_k(s)>0$. [CXVI](ALFA_CXVI.md) wcześniej dawała (116.2). [CXVII](ALFA_CXVII.md) nadal wyklucza ogólne (107.5). |
| Nieregularne wagi i grupy, maksimum ograniczone kosztem | [CXXVII](ALFA_CXXVII.md)–[CXXIX](ALFA_CXXIX.md) stosują odstęp zależny od kosztu. [CXXX](ALFA_CXXX.md)–[CXXXIII](ALFA_CXXXIII.md) obejmują także graniczną gęstość $\tau=\Gamma$ w drugim wierszu (96.2), przy założeniach XCVI. |
| Kryterium dla gęstych grup z (78.2) | [CXXXIV](ALFA_CXXXIV.md)–[CXXXVII](ALFA_CXXXVII.md) dają $\limsup E_r=C_*$ i przy $C_*>B_k$ równoważność istnienia granicy z (134.4) pod warunkami (134.1)–(134.2). Dla $C_*=B_k$ oba warunki odpadają. [CXXXVIII](ALFA_CXXXVIII.md) pokazuje dwie wartości granicy i przykład bez granicy. |
| Gęsta lista i dodatkowe grupy z lukami ilorazowymi | [CXXXIX](ALFA_CXXXIX.md) daje $E_r=M(r)+o(1)$ przy podanych założeniach. [CXL](ALFA_CXL.md) wyznacza oba końce oscylacji i częstości z wagą $1/(r\log r)$ w trzecim przykładzie CXXXVIII. |
| [CXLI](ALFA_CXLI.md)–[CXLII](ALFA_CXLII.md) i [CXLVII](ALFA_CXLVII.md) | Znak w (141.1) jest algebraiczny. W (142.1) skontrolować rozmiar $p_*+1$ również przy $p_*=r$. W (147.1) sprawdzić zachowanie odcięcia przy tym samym $r$. |
| [CXLIII](ALFA_CXLIII.md) | Koszt pionów i końców w (143.3), skok po odcięciu i dobór $d$ po ustaleniu zapasu. |
| [CXLIV](ALFA_CXLIV.md)–[CXLVI](ALFA_CXLVI.md) | Dwa zastosowania (145.1), iteracja przy stałym podniesieniu, zachowanie kosztu w (146.2) i zależności LXXIX, CXXV–CXXVI. |
| [CXLVIII](ALFA_CXLVIII.md)–[CLI](ALFA_CLI.md) i [CLV](ALFA_CLV.md) | Sprawdzić (148.2), wybór faz, krok dwa w CL, jednoczesne zamrożenie kart, normy przy (155.1). |
| [CLII](ALFA_CLII.md) | Reszta (36.2) przy nieskończoności, zanik na skoku, użycie profilu obciętego w CXIX. |
| [CLIII](ALFA_CLIII.md)–[CLIV](ALFA_CLIV.md) | Zera mianownika i znaki przy brzegu. Zastosowanie w (50.1) zależy od CXIV. |
| [CLVI](ALFA_CLVI.md)–[CLVIII](ALFA_CLVIII.md) | Zmiana pionu dla wpisów, przywracanie skoku, użycie profilu obciętego i porównanie odwrotności. |
| [CLIX](ALFA_CLIX.md) | Stała niezależna od szerokości bloku w (159.2) i wspólne odniesienie dla wcześniejszych bloków. |
| [CLX](ALFA_CLX.md)–[CLXII](ALFA_CLXII.md) | Pochodna wzdłuż progu, zapas siatki, pięć pochodnych w CXIII i (162.1). |
| [CLXIII](ALFA_CLXIII.md)–[CLXVIII](ALFA_CLXVIII.md) | Krzywizna obu siodeł, pion zależny od punktu, prostokąt zespolony, skok przy styku, wariacja i znak w (167.2), granica jądra w CLXVIII. |
| [CLXIX](ALFA_CLXIX.md)–[CLXXI](ALFA_CLXXI.md) | Wybór poziomu na łuku, sumowanie po odjęciu wierszy, przedział czasu przesunięty poza skok. |
| [CLXXII](ALFA_CLXXII.md)–[CLXXV](ALFA_CLXXV.md) | Nieparzystość szeregu przy nieskończoności, łuk zamiast środka pionu, zapas kąta i lewy bok w (174.1). |
| [CLXXVI](ALFA_CLXXVI.md)–[CLXXIX](ALFA_CLXXIX.md) | Pomiary całego bloku, odtworzenie danych Hermite’a, zmiana drogi i wybór czasów przy dodatnim brzegu. |
| [CLXXX](ALFA_CLXXX.md)–[CLXXXIII](ALFA_CLXXXIII.md) | Stałe w (180.1), przypadek tożsamościowy w (181.1), dokładne porównania, odtworzenie (183.2). |
| [CLXXXIV](ALFA_CLXXXIV.md)–[CLXXXV](ALFA_CLXXXV.md) | Wybór punktu po zaokrągleniu, osłona przez zera, wspólne przesunięcie listy i względny błąd (185.3). |
| [CLXXXVI](ALFA_CLXXXVI.md)–[CLXXXVIII](ALFA_CLXXXVIII.md) | Zmienny promień, dwa wybory maksimum, błąd mieszany w (188.2) przy fazie bliskiej $\pi$. |
| [CLXXXIX](ALFA_CLXXXIX.md) i [CXCIII](ALFA_CXCIII.md) | Filtr dużej pochodnej, cięcia (193.2), projekcja i cofnięcie filtra dla $o(A)$ węzłów. |
| [CXC](ALFA_CXC.md)–[CXCII](ALFA_CXCII.md) | Pochodne dokładnych progów, wspólna droga grup, odtworzenie amplitudy i błąd po sumowaniu. |
| [CXCIV](ALFA_CXCIV.md)–[CXCV](ALFA_CXCV.md) | Równości, krotności, otwarty brzeg oraz kryterium zakończenia (195.1). |
| [CXCVI](ALFA_CXCVI.md)–[CXCVIII](ALFA_CXCVIII.md) | Znak w (196.1), zanik stałej, oba końce prostej, koncentracja (197.5) i błędy certyfikatów. |
| Podciągi zerowe w obu klasach XCIX | [CII](ALFA_CII.md)–[CIII](ALFA_CIII.md) wyprowadzają (35.2) przy $2k\notin\mathbb Z$, w szczególności dla $0<k<1/2$. Projekt (103.4) obejmuje także $\liminf M=0<\limsup M$. Dowód o potęgach działa ponadto przy (103.2). |
| Zanik granicy w klasach XCIX | [C](ALFA_C.md) oraz [CIV](ALFA_CIV.md)–[CVI](ALFA_CVI.md) przy $1-2/\pi\le k<1/2$, $C_*=0$ porównują skok w zerze z wkładem wag. Projekt (105.4) dotyczy dokładnych działań. W (106.5) rozstrzygamy zgodność pierwszych poprawek. |
| Podciągi zerowe także przy dodatniej granicy górnej, $k_c\le k<1/2$ | [CXVIII](ALFA_CXVIII.md)–[CXIX](ALFA_CXIX.md) dają $E_r=\max(M(r),J(r))+O(\log\log r/\log r)$ w klasach XCIX przy (118.1), w szczególności gdy $\Gamma>1$. |
| Sprawdzenie przejścia do znaku | [CI](ALFA_CI.md) sprawdza dane XX.2 i XXIII w XC oraz C, a (108.5) w [CVIII](ALFA_CVIII.md) wykorzystuje pierwszy moment w przypadku dużej wariacji na karcie wewnętrznej. |
| Pierwsza niecałkowita potęga w zerze, warunki [XXXVI §1](ALFA_XXXVI.md) | Dla szeregów z $k\ge1/2$ i sum skończonych z $k>1-2/\pi$ projekt [XXXVIII (38.1)](ALFA_XXXVIII.md) daje $m_f(r)-2r\sim(2/k)r/(\log r\,\log\log r)$. Próg (38.7) uwzględnia parzystość rozmiaru. |
| Dwa pierwsze składniki theta i pełna suma, $k>1/2$, $2k\notin\mathbb Z$ | Różnica minimów pary i pełnej sumy jest asymptotycznie równa $k\log r/\log\log r$ przez (38.9). |
| Co najmniej dwa składniki z XXV | $C_f=2$, deficyt ma główny wyraz $(2+\pi(k-1))r/(k\log r)$. Równanie (25.6) z (25.1) daje dokładność $O_F(1)$. |
| Zmiana drugiego parametru zaniku przy ustalonych $k,a_1$ | Różnica minimów rzędu $r/\log^2 r$ z jawnym współczynnikiem w XXV §5. |
| Zmiana różnicy stopni albo efektywnej amplitudy przy ustalonych $k,a_1,a_2$ | Wzór (25.3) rozróżnia skale $\log^2 r$ i $\log r$. |
| Zmiana dalszych składników przy zgodnych danych (25.4) | Różnica co do modułu najwyżej 2 od pewnego rzędu. Sama zgodność granicznych amplitud jest za słaba, zob. (25.8). |

Dla $\exp(-\exp(t^2))$ dodanie $b\exp(-4\exp(t^2))$ przy dowolnym **ustalonym** $b>0$ zmienia współczynnik z 1 na 2 według [XXXII (32.7)](ALFA_XXXII.md) i XXV. Dla pary i pełnej theta przy $k=3/2,5/2,\ldots$ obie granice wynoszą 2 przez różne mechanizmy. Według [XXXVIII §5](ALFA_XXXVIII.md) i (21.2) para potrzebuje wtedy asymptotycznie o $(2+\pi(k-1))r/(k\log r)$ więcej całkowań niż pełna suma. [Stan i następny krok](STATUS.md#kolejnosc) obejmują ustalenie znaku i skali poprawek oraz niezależną kontrolę dowodów.

**Dokładniejsze statystyki.** [XLIII](ALFA_XLIII.md) wyprowadza przy H1–H2 częstości trafień testu brzegowego, błędów ustalonej wielkości i okien równych minimów z błędem $O(1/\log^2 N)$ na bloku. Przy H3 dochodzi rozkład wspólny z długością przedziałów ujemnego znaku. [XLVI](ALFA_XLVI.md) uzupełnia H1 przy wyjątkowym odstępie (46.1). W efekcie zakres obejmuje całą klasę XXV dla każdego ustalonego $B>0$.

**Test zgodności Sry.** W projekcie etapu 72 przy wcześniejszych przesłankach otrzymano, dla $L=\log\log r$, $y_0=\pi/(2\sqrt2)$,

$$
\frac{(2r-m_{\rm Sra}(r))\log r}{4r}
=z(L-\log y_0)+O\left(\frac{(\log r)^{-1/40}}{L}\right),
$$

gdzie $z$ spełnia

$$
Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0).
$$

Wiodący współczynnik to $\sqrt2\pi-4$. Zadanie polega na audycie obydwu stron dowodu i zidentyfikowaniu, które parametry geometrii konturu i transformaty należy zastąpić przy zmianie $F$ lub $\alpha$. Nie przenosimy stałej Sry na inne funkcje bez dowodu. [Porównanie §3](AUDYT_1_8.md) sprawdza końcowe składanie obu nierówności, zależności od wcześniejszych etapów i różnicę między parą theta a pełnym jądrem Sry.

**Kryterium ukończenia G07:** wspólne równanie lub klasa równań wyznaczających deficyt, niezależna kontrola górnej i dolnej strony, osobna reszta analityczna. Zbieżność szeregu modelowego nie oznacza zbieżności szeregu rzeczywistego minimum.

<a name="g08"></a>

## G08. Mapa parametrów i dokładne minima

Budujemy mapę $(F,\alpha,r)\mapsto m_{F,\alpha}(r)$, ale dopiero po ustaleniu warunków ogólnych. Dla każdej funkcji i rzędu chcemy uzyskać ścisłe, obliczalne granice

$$
L(F,\alpha,r)\le m_{F,\alpha}(r)\le U(F,\alpha,r).
$$

Dokładne minimum znamy wtedy, gdy przedział zawiera dokładnie jedną liczbę całkowitą. Sama asymptotyka z błędem względnym dążącym do zera nie wystarcza do ustalenia zaokrąglenia.

**Przykład z niecałkowitą potęgą.** Dla $f(t)=\exp(-\exp(t^{3/2}))$ [XXXVIII §6](ALFA_XXXVIII.md#cert) i [weryfikator](verify_alfa_xxxviii.py) dają $m_f(51)\ge103$, $m_f(101)\ge206$, $m_f(109)\ge223$, $m_f(131)\ge268$ i $m_f(151)\ge309$. Przedziałowa kongruencja wyznacza znak w zerze. Poprzedni wynik $m_f(101)\ge199$ z [XXXIV §4](ALFA_XXXIV.md) używa innego argumentu. To dolne granice dla jednej wagi, niezależne od asymptotyki.

**Przykład z potęgą całkowitą.** Dla $f(t)=\exp(-\exp(t^2))$ [XLVIII](ALFA_XLVIII.md) i [weryfikator](verify_alfa_xlviii.py) dają sześć dolnych granic, w tym $m_f(100)\ge89$, $m_f(200)\ge180$ przez rząd 199 oraz $m_f(233)\ge211$. Wcześniejszy wynik $m_f(100)\ge35$ z [XXVII §5](ALFA_XXVII.md) ma [osobny weryfikator](verify_alfa_xxvii_r100.py) oparty na 101 ścisłych nierównościach. [LV](ALFA_LV.md) potwierdza ponownie 233 i dodaje pięć rozmiarów, w tym 499, 550 oraz 552. Dokładne minima pozostają otwarte.

Metoda certyfikacji:

- świadek ujemnego podpisanego minoru na niższym poziomie;
- dowód ochrony wszystkich potrzebnych znaków na wyższym poziomie;
- osobne traktowanie otoczenia zera, części zwartej i ogona;
- kompaktyfikacja i kongruencja do macierzy o kontrolowanej inercji;
- arytmetyka przedziałowa z dowodem osłony całego przedziału, nie jedynie próbkowanie;
- algorytm raportujący niepowodzenie certyfikacji zamiast zgadywać znak.

**Kryterium ukończenia G08:** reprodukowalny format certyfikatów i co najmniej jeden nowy dokładny przykład spoza theta, wraz z testem R5.

<a name="g09"></a>

## G09. Biblioteka formalna i audyt

Rozdzielamy moduły matematyczne:

| Moduł | Zawartość |
|---|---|
| Algebra | Minory, kongruencja, inercja, Schur, Cauchy–Binet, Toda |
| Analysis | Całkowania, momenty, gładkość, kryteria zlania węzłów |
| Compactification | Normalizacja jetów, granice i jawne reszty |
| Models | Dokładne przykłady i kontrprzykłady |
| Asymptotics | Siodła, osłony jednostajne, granice rzędu i deficyt |
| PowerDeformation | Parametry $\alpha$, Mellin, reżimy osobliwe |
| ThetaApplication | Weryfikacja hipotez dla pełnej theta |
| Certificates | Sprawdzalne obliczenia przedziałowe i ich most do twierdzeń |

Nazwy modułów są propozycją organizacyjną, nie deklaracją istniejących plików Lean.

Formalizację zaczynamy od stabilnych lematów G00–G03 i modeli G01, nie czekając na wszystkie wyniki asymptotyczne. Nie kopiujemy do Lean przesłanki równoważnej docelowemu twierdzeniu jako pozornego dowodu.

Każde twierdzenie otrzymuje identyfikator, listę dokładnych założeń, źródło, zależności, testy i jeden status: definicja/tożsamość; dowód analityczny do audytu; twierdzenie warunkowe; certyfikat obliczeniowy; formalnie zweryfikowane; otwarte; obalone.

**Warunek akceptacji:** osobne sprawdzenie importu, standardowy audyt aksjomatów, brak niedowiedzionych przesłanek ukrytych w strukturach lub nazwach. Przy wyniku warunkowym zachować listę otwartych przesłanek.

<a name="g10"></a>

## G10. Publikacja i relacja z RH

Publikację organizujemy według twierdzeń ogólnych, nie chronologii prób:

1. definicje i dokładne przykłady;
2. ogólna kompaktyfikacja oraz teoria momentów;
3. kryteria istnienia i klasyfikacja wzrostu;
4. teoria deformacji i deficytu;
5. zastosowania: theta, Nuttall, Sra;
6. przykłady poza theta, certyfikaty i formalizacja;
7. ograniczenia metody i problemy otwarte.

Zbadać literaturę o totalnej dodatniości, regularności znaków, jądrach Hankela, układach Czebyszewa, wielomianach ortogonalnych, układzie Toda, asymptotyce Wrońskianów i metodach certyfikacji. W szczególności oddzielić znane twierdzenia od nowych zastosowań, nowych osłon jednostajnych i nowych wyników asymptotycznych.

Tor dotyczący $D(n,r)$ i RH pozostaje odrębny. Można wykorzystać wspólną algebrę kongruencji, ale nie utożsamiać wyznaczników współczynników funkcji xi z wyznacznikami pochodnych całkowanej theta. Żaden wynik o $m_f(r)$ nie zostanie uznany za dowód RH bez osobnej, ścisłej implikacji. Podstawowy program ma być bezwarunkowy względem RH; ewentualne wyniki warunkowe oznaczać wyraźnie.

<a name="g11"></a>

## G11. Kolejność wykonania i następne zadania

Poniższa kolejność i pierwsze zadania pochodzą z pierwotnego planu. [Aktualna lista prac](STATUS.md#kolejnosc) uwzględnia późniejsze wyniki.

| Priorytet | Zadanie | Bramka wyjścia |
|---|---|---|
| 1 | G00–G01: definicje, modele, monotoniczność | Dowody i zestaw testów |
| 2 | G02: ogólna kongruencja i osłona perturbacji | Jawna norma, próg ogona |
| 3 | G03: momenty i koncentracja dla rosnącego rzędu | Dokładna reprezentacja, nietrywialne kryterium |
| 4 | G04: istnienie dla klas funkcji | Warunki wystarczające na całej półosi |
| 5 | G05–G06: asymptotyka i klasyfikacja | Dolna i górna granica dla wspólnej klasy |
| 6 | G07: deficyt | Dopasowane oszacowania z kontrolą reszty |
| 7 | G08: dokładne minima | Certyfikaty dla rzeczywistych funkcji |
| Równolegle | G09–G10: Lean i literatura | Audyt każdego stabilnego twierdzenia |

**Pierwsze zadanie wykonawcze (G00.1–G03.1):** sformalizować monotoniczność względem całkowania; zweryfikować dokładne modele $m=0$ i $m=\infty$; wyprowadzić normową wersję ogólnej kongruencji, a następnie zbadać kryterium koncentracji z G03 dla rzędu 2 w rodzinie jednoskładnikowej i dwuskładnikowej. Nie rozpoczynać od ponownego rozwiązywania szczególnego przypadku theta.

**Drugi krok:** zwiększać rząd kryterium koncentracji, szukając właściwego modelu granicznego macierzy. Najpierw udowodnić kryterium dla szerokiej klasy, następnie zweryfikować wszystkie jego hipotezy dla theta i $\Phi(t^\alpha)$.

**Reguła dalszych etapów:** każdy etap ma zawierać nowe twierdzenie, ścisły kontrprzykład, dokładne oszacowanie albo precyzyjnie zidentyfikowaną i zredukowaną przeszkodę. Testy numeryczne są wsparciem, nie zamiennikiem dowodu. W przypadku niepowodzenia należy zapisać jego przyczynę, zamiast przesuwać nieudowodnione założenie do następnego etapu.

**Ostateczny cel:** nie tylko ustalić liczbę całkowań dla funkcji theta, ale wyjaśnić matematycznie, które własności funkcji wymuszają określony reżim regularizacji, skąd bierze się stała wiodąca i jak kontrolować odchylenia od niej.
