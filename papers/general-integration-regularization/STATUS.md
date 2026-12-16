# Ogólna teoria deficytu · stan badań

**16 grudnia 2026 · po [Alfie XXXVIII](ALFA_XXXVIII.md) · [Pełny plan G00–G11](README.md) · [PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241)**

> **G07 · znak poprawki.** [Alfa XXXVIII](ALFA_XXXVIII.md) zawiera projekt dowodu $m_f(r)-2r\sim (2/k)r/(\log r\,\log\log r)$, gdy w zerze zostaje niecałkowita potęga i zachodzą założenia [XXXVI §1](ALFA_XXXVI.md). Zakres to $k\ge1/2$ dla szeregów i $k>1-2/\pi$ dla sum skończonych. Nadwyżka ma współczynnik $4/3$ dla $\exp(-\exp(t^{3/2}))$ i $8/3$ dla pełnej $\Phi(t^{3/4})$. Próg (38.7), pary rzędów (38.8) i porównanie (38.9) czekają na niezależny audyt.
>
> **G08 · wynik skończony.** Dla $\exp(-\exp(t^{3/2}))$ mamy [pięć certyfikatów](ALFA_XXXVIII.md#cert) przekroczenia $2r$, w tym $m_f(101)\ge206$ i $m_f(151)\ge309$. Są to dolne granice dla pojedynczej wagi. Certyfikaty minimów pełnej theta przy $k=3/2$ nadal kończą się na 218.
>
> **Następny problem.** Dla pojedynczej wagi przy całkowitym $k\ge2$ ustalić znak i skalę $r-m_f(r)$. Zacząć od $k=2$ i równania końców z [XXX](ALFA_XXX.md) przy $p/q\to2$, $b\to0$. Osobno pozostają niskie wykładniki z [XXXVIII §7](ALFA_XXXVIII.md) i [niezależny audyt](#audyt).

| Przykład | Wynik i status |
|---|---|
| Jeden składnik z XXVI, całkowite $k\ge2$ | [XXVII](ALFA_XXVII.md) i [XXXII](ALFA_XXXII.md) dają $r-O_f(r/\log\log r)\le m_f(r)\le\lceil(1+\xi)r\rceil$ dla każdego ustalonego $0<\xi<1$ od pewnego rzędu. |
| Dodanie drugiego składnika | W przykładzie [XXXII §4](ALFA_XXXII.md) przy $k=2$ i ustalonej dodatniej wadze dodanie drugiego składnika podwaja asymptotyczny koszt. Dla zgodnych danych (25.4) dodawanie dalszych składników zmienia koszt o najwyżej dwa całkowania od pewnego miejsca. |
| $f(t)=\exp(-\exp(t^k))$ | Dla $k=1$ koszt wynosi 0. Dla całkowitych $k\ge2$ współczynnik to 1 przez [XXXII](ALFA_XXXII.md), dla niecałkowitych $k>0$ wynosi 2 przez [XXXIV](ALFA_XXXIV.md). Dla $k=2$ mamy też [$m_f(100)\ge35$](verify_alfa_xxvii_r100.py). |
| Para i pełna theta | Dla $k>1/2$, $2k\notin\mathbb Z$ projekt [XXXVIII §5](ALFA_XXXVIII.md) daje różnicę minimów $\sim k\log r/\log\log r$ na niekorzyść pary. Dla $k=3/2,5/2,\ldots$ obie granice ilorazu wynoszą 2, a poprawki mają przeciwne znaki. |
| Mniejsze wykładniki | [XXXIV](ALFA_XXXIV.md) i [XXXV](ALFA_XXXV.md) nadal dają $2r+O_f(r/\log r)$ przy (35.2). Dla pełnej theta (35.2) wymaga $2k\notin\mathbb Z$. Przypadki $k=1/2,1$ pełnej theta mają osobne wcześniejsze argumenty. |

> **Koniec G07** wymaga zgodnych oszacowań z obu stron oraz kontroli błędu dla rzeczywistej liczby całkowań w każdej objętej wynikiem klasie funkcji.

[Lista kroków](#kolejnosc) · [Kiedy kończymy](#koniec) · [Wyniki kontrolne](#zrodla)

**Co mierzymy?** $m_f(r)$ to najmniejsza liczba całkowań, po której wszystkie wymagane wyznaczniki do rzędu $r$ mają właściwy znak. Gdy iloraz $m_f(r)/r$ ma skończoną dodatnią granicę $C_f$, deficyt wynosi $\Delta_f(r)=C_f r-m_f(r)$. Liczba $2r-m_f(r)$ jest porównaniem z prostą $2r$, dopóki dla danej klasy nie uzasadnimy $C_f=2$.

## Mapa całego programu

**Do audytu** oznacza, że istnieje zapis dowodu. **Warunkowe** wskazuje na zależność od niewykazanych przesłanek. **Certyfikat** obejmuje podany skończony zakres. Formalizację w Lean odnotowujemy osobno.

| Etap i link do planu | Co już mamy | Czego jeszcze brakuje |
|---|---|---|
| [G00](README.md#g00) Definicje | Definicje ustalone. Dowód zachowania znaków przy całkowaniu do audytu. | Sprawdzić spójność wersji ścisłej i słabej, przypadków brzegowych oraz nieskończonego minimum. |
| [G01](README.md#g01) Modele | Modele do audytu. Gauss ma koszt zero. Dla $e^{-t}+e^{-2t}$ żaden poziom nie wystarcza już przy $r=2$. | Zebrać przykłady i obalone tezy w jeden zestaw testów. |
| [G02](README.md#g02) Kongruencja | Kongruencja i kryterium normowe do audytu. Granica dla ustalonego rzędu. | Wskazać dla każdej klasy, od jakiego miejsca osłona działa przy rosnących $r,m$. |
| [G03](README.md#g03) Momenty | Do audytu są kryterium wariancyjne rzędu 2, testy wyższych rzędów i rekurencja Tody. | Dokończyć audyt indeksów oraz przejścia od samych momentów do pochodnych przy $m\le 2r-2$. |
| [G04](README.md#g04) Istnienie | Dowód do audytu przenosi znak z ogona przy warunku na rangę. Są kontrprzykłady bez tego warunku. | Zestawić dla badanych rodzin hipotezy, zakres zastosowania i przypadki wyłączone. |
| [G05](README.md#g05) Wzrost | Konstrukcje do audytu dają m.in. $m_f(r)=2r-2$ dla klasy szeregów z G05-E1a. Inne przykłady dają wzrost ponadliniowy lub brak granicy ilorazu. | Skontrolować niezależnie współczynnik 1 z XXXII i współczynnik 2 z XXXIV–XXXV. |
| [G06](README.md#g06) Deformacje | Liniowa granica górna z G06.1 do audytu. [XXV §1](ALFA_XXV.md) podaje warunki na sumę, stopnie, zbieżność i analityczność w zerze, [XXXII](ALFA_XXXII.md) obejmuje pojedynczą wagę przy całkowitym $k\ge2$. [XXXIV](ALFA_XXXIV.md) i [XXXV](ALFA_XXXV.md) obejmują pierwszą niecałkowitą potęgę w zerze. | Zbadać $k=1$ z wielomianem i zmienne parametry. Uniwersalna teza o różnicy do dwóch jest fałszywa. |
| **[G07](README.md#g07) Deficyt** | [XVIII](ALFA_XVIII.md)–[XXII](ALFA_XXII.md) zawierają projekt dowodu H1–H3 i rozkład błędu dla pełnej theta przy ustalonych połówkach od $3/2$. [XXIII](ALFA_XXIII.md)–[XXVI](ALFA_XXVI.md) dają audyt wewnętrzny i porównanie klas z G06, w tym (25.2)–(25.4). Dla klasy wieloczynnikowej mamy równanie z XV. [XXXVI](ALFA_XXXVI.md)–[XXXVIII](ALFA_XXXVIII.md) dają projekt poprawki przy niecałkowitej potędze. | Ustalić poprawkę dla XXXII i zakresów z XXXVIII §7. Pozostaje niezależny audyt i porównanie z XV, Nuttallem i Srą. |
| [G08](README.md#g08) Minima | Certyfikaty dla theta i przykładów spoza niej, w tym (27.8) i [XXXVIII §6](ALFA_XXXVIII.md#cert) dla pojedynczych wag. Dla $\alpha=3/2$ od 219 do 230 mamy tylko dolne granice. | Ujednolicić odtwarzanie certyfikatów i test zgodności z [R5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean). |
| [G09](README.md#g09) Audyt i Lean | Są testy algebraiczne i przedziałowe oraz wykazy zależności w notatkach. | Nadać twierdzeniom wspólne identyfikatory, powiązać źródła i testy. Formalizację tej teorii zacząć od G00.1 i G02.1. |
| [G10](README.md#g10) Publikacja | Wstępne porównania z literaturą. | Dokończyć przegląd i złożyć tekst według twierdzeń, z osobną listą ograniczeń. |
| [G11](README.md#g11) Kolejność | Plan wyznacza kolejność prac. Ta strona pokazuje aktualny etap. | Po każdym etapie aktualizować wyniki, otwarte pytania i następny krok. |

<a name="kolejnosc"></a>
## G07 · kolejność dalszych prac

Zaznaczenie oznacza wykonanie opisanej czynności. Przygotowanie dowodu warunkowego i sprawdzenie jego założeń to osobne czynności.

- [x] Wyprowadzić równanie progu oraz dwustronne oszacowanie minimum dla klasy z Alfy XV, tw. XV.1. Dowód czeka na audyt.
- [x] Oddzielić koszt sprawdzania początku półosi od pełnego minimum i zapisać zależności w Alfie XVII.
- [x] **H1 — próg i faza modelu.** Wyprowadzić oba współczynniki i kontrolę dwóch pochodnych reszty dla ustalonego $k=3/2,5/2,\ldots$ (XVIII §1). Powiązanie ze znakiem rzeczywistego wyznacznika sprawdzamy w H2.
- [x] **H2 — dwa zakresy.** Dowód dodatniości dla $p\le\eta m$ na całej półosi przy dużym $m$ oraz dla $\pi\exp(4t^k)\ge C_0 r$ na każdym poziomie (XVIII §2). Stałe są egzystencjalne.
- [x] **H2 i H3 — wspólna część.** Udowodnić lemat o błędzie wyznacznika po odjęciu wierszy i kolumn. Wyprowadzić dokładną normalizację momentów i osłonę reszty Taylora na pierwszym pionie w pobliżu zera (XVIII §§3–6).
- [x] **H2 i H3 — miara.** [XIX](ALFA_XIX.md) daje rozkład (19.1) na wspólnej wysokości z wariacją reszty $\le \exp(-c q\varepsilon^3)$. [XX §§1–2](ALFA_XX.md) kontrolują dwie wagi pomocnicze i pozostałą część drugiej drogi.
- [x] **H2 i H3 — jądro.** [XX §§3–4](ALFA_XX.md) podają dowód odwracalności macierzy odniesienia, łącznie z punktem styku przy obcięciu, oraz wzór (20.1). Zakres $|Z|\le q^{1-\sigma}$ dla ustalonego $0<\sigma<1$.
- [x] **H2 — pozostałe rozmiary.** [XXI §§1–5](ALFA_XXI.md) wykluczają zera w obszarze zewnętrznym i ustalają znak mianownika. Wniosek opiera się na XX.2 także poza obszarem dwóch siodeł.
- [x] **Obie strony dla pełnej theta.** [XXI §6](ALFA_XXI.md) daje (21.1) i regułę zaokrąglenia (21.6) poza wskazanymi pasami. Świadek dolny ma rozmiar $p=r$.
- [x] **H3 i rozkład błędu.** [XXI §5](ALFA_XXI.md) obejmuje H3 z $K=2$. [XXII](ALFA_XXII.md) przechodzi od lokalnego testu do rzeczywistego $b_r$. Błąd dystrybuanty na bloku wynosi $O_k(1/\log N)$, a reszta w oszacowaniu średniej i maksymalnej różnicy na bloku wynosi $O_k(1)$.
- [x] **Wewnętrzna kontrola XX.2.** [XXIII](ALFA_XXIII.md) sprawdza odbicie, parzystość $p$, jednostajną normę operatora Cauchy'ego i pierwszą kolumnę aż do końca obcięcia w obu zastosowaniach.
- [x] **Wewnętrzna kontrola XIX i XXI.** [XXIV](ALFA_XXIV.md) podaje wyraz wiodący dla obu znaków $a$, ilościową lukę dla $B_3>B$ oraz kolejność wyboru stałych w obszarze zewnętrznym.
- [x] **Porównanie w G06.** [XXV](ALFA_XXV.md) porównuje funkcje o różnych parametrach zaniku, stopniach wielomianów i wagach. W (25.8) podaje przykład, dlaczego sama równość granicznych amplitud nie wystarcza do (25.4).
- [x] **Jedna waga, górna granica.** [XXVI](ALFA_XXVI.md) wyklucza ciąg zer przy $p/q\to1$ i $\varepsilon\to0$ bez ograniczenia ich względnego tempa. To daje (26.1) przez sprzeczność.
- [x] **Jedna waga, dolna granica.** [XXVII](ALFA_XXVII.md) wymusza co najmniej $r$ zmian znaku jednej kombinacji pochodnych. [XXVIII](ALFA_XXVIII.md) kontroluje koszt interpolacji na początku. To daje (27.1) niezależnie od górnej granicy.
- [x] **Skończone sumy.** [XXIX](ALFA_XXIX.md) oddziela przypadek całkowity od różnicy po obrocie wokół zera. (29.1) obejmuje także $0<k<1$. Nie przenosi się go tym dowodem na nieskończoną sumę theta.
- [x] **Świadek G08.** [XXVII §5](ALFA_XXVII.md) i [weryfikator](verify_alfa_xxvii_r100.py) wykluczają poziom 34 w rzędzie 100 dla $f(t)=\exp(-\exp(t^2))$.
- [x] **Współczynnik 1.** [XXX](ALFA_XXX.md) daje geometrię przy $1<\lim p/q<2$, [XXXI](ALFA_XXXI.md) kontroluje ucięcie Taylora, [XXXII](ALFA_XXXII.md) przedłużenie wymierne i złożenie z (27.1).
- [x] **Współczynnik 2 dla skończonych sum.** [XXXIII](ALFA_XXXIII.md) wymusza zły znak przy pierwszej niecałkowitej potędze, nawet gdy znikają wcześniejsze wyznaczniki. [XXXIV](ALFA_XXXIV.md) daje niezależny zakres dodatni (34.2) i dwustronne oszacowanie przy niecałkowitym $k$.
- [x] **Pełna theta i szeregi.** [XXXV](ALFA_XXXV.md) sprawdza osłony sum oraz znak $\Phi''(0)$. Przesłankę (35.2) dla pełnej theta spełniają dokładnie $k>0$ z $2k\notin\mathbb Z$.
- [x] **Świadek G08.** [XXXIV §4](ALFA_XXXIV.md) i [weryfikator](verify_alfa_xxxiv_r101.py) wykluczają poziom 198 w rzędzie 101 dla jednej wagi przy $k=3/2$.
- [x] **Pasmo przy $p/q=1$.** [XXXVI](ALFA_XXXVI.md) rozdziela transformatę w dodatnim punkcie, [XXXVII](ALFA_XXXVII.md) przenosi skok na oś rzeczywistą. [XXXVIII](ALFA_XXXVIII.md) daje projekt obu granic z poprawką mniejszą od $r/\log r$ i ujemnym deficytem w klasie (38.1).
- [x] **Porównanie i parzystość.** Równanie (38.4), zaokrąglenie (38.7), pary kolejnych rzędów (38.8) i różnica minimów pary i pełnej theta w (38.9). Wyniki do audytu.
- [x] **G08 ponad $2r$.** [Weryfikator](verify_alfa_xxxviii.py) wyklucza poziomy 102, 205, 222, 267 i 308 odpowiednio dla rzędów 51, 101, 109, 131 i 151 przy jednej wadze z $k=3/2$.
- [ ] **Pasmo przy $p/q=2$.** Dla jednej wagi przy całkowitym $k\ge2$ kontrolować łącznie $b\to0$, $\arg A\to\pi$ i zanik zapasu w (30.8). Ustalić, po której stronie $r$ wypada minimum.
- [ ] **Małe wykładniki.** Przy (35.2) dla szeregu i $0<k<1/2$ sprawdzić, czy można utrzymać zbieżność aż do drogi (37.2). Dla $k\le1-2/\pi$ zbadać, czy potrzebne jest inne siodło przy końcu łuku.
- [ ] **Niezależna weryfikacja XVIII–XXXVIII.** Sprawdzić dowody na rzeczywistych drogach według listy niżej. Osobno zaznaczyć poprawki i ich wpływ na każdy wniosek.
- [ ] **Porównanie klas.** Zestawić parametry, skalę i resztę z Alfą XV, przypadkiem Nuttalla oraz [projektem Sry #240](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/240). Dla Sry sprawdzić obie strony oszacowania z etapu 72 i zależności późniejszych poprawek.
- [ ] **Dokładniejsze statystyki.** Sprawdzić odrębne argumenty XVII dla częstości $g(r)=h$ i rozkładu wspólnego. Błąd z (22.1) jest za duży do ustalenia współczynnika przy $g(r)=0$.

<a name="audyt"></a>
## Zależności i niezależny audyt G07

Zaznaczenia powyżej dotyczą zapisania argumentów. Każdy z poniższych punktów wymaga kontroli wykraczającej poza test na skończonym przykładzie.

| Co sprawdzić | Gdzie to wpływa na wynik |
|---|---|
| XX.2, skoki w obu kartach, rzeczywistość, granice w węzłach i norma Cauchy'ego dla malejącej soczewki. Szczególnie $\chi\asymp a\to0$ i odzyskanie pierwszej kolumny w końcu obcięcia. | W XX.1 odwracalność macierzy pierwszej wagi. W XXI §4 odwracalność macierzy pełnej na skończonej drodze z prawej strony. Oba zastosowania są potrzebne do ustalenia znaku. |
| XIX (19.3)–(19.7) dla ujemnego $a$, pion w zerze, przesunięcie $\varepsilon^5$, zbieżność theta i oba poziome odcinki. XX §§1–2, spadek fazy i odległość od $\Sigma$. | Wariacja poza oknami w XVIII §3 i błąd po normalizacji w (20.1), także przy rosnącej amplitudzie. |
| XXI §§2–4 i XXIV §5, podział zakresów, analityczność pełnej wagi i wybór $V$ przed $M_0$ przy $\theta\to1$. | Znak zewnętrzny (21.3), dodatniość czynnika odniesienia oraz kierunek nierówności H2 i H3. |
| XVIII §§1–2, pochodne progu H1 oraz ścisłe znaki dla małych rozmiarów i na dalekim ogonie. XXI §6, kolejność wyboru stałych przy zaokrągleniu. | Obie strony (21.1) używają H1 i H2. Do (21.1) nie jest potrzebne H3. |
| XXII, tożsamość (22.5), cztery graniczne węzły, wspólny czas $t$ i kompletność maksimum $b_r$. | H3 wchodzi dopiero przy przejściu od (22.6) do (22.7) dla pełnego $b_r$. |
| [XXV](ALFA_XXV.md), warunek w zerze, czynnik $\exp(\Delta L)$ i zapas między wagami w (24.3), także przy $\Delta<0$. | (25.1)–(25.4) dla klas spoza theta. W (25.4) trzeba zgodności pełnego modelu wiodącego obu wag. |
| [XXVI](ALFA_XXVI.md), deformacja od zera, (26.3) przy $\theta\to1$, ukośne półproste (26.4) i kontrola momentu stopnia $2p-2$. | Stała oszczędność procentowa dla pojedynczej wagi i liniowa skala różnicy po dodaniu drugiej. Ten krok nie jest przesłanką XXV. |
| [XXVII](ALFA_XXVII.md), argument dla słabego znaku, dwa przedziały i porównanie (27.7) przy $n=\lceil A r/\log\log r\rceil$. | Dolny współczynnik 1. Dla (27.8) potrzebny jest tylko lemat XXVII.2, niezależność w §5 i arytmetyka przedziałowa. |
| [XXVIII](ALFA_XXVIII.md), jednostajność (28.2)–(28.7), odstępy częstotliwości i kolejność wyboru $M,R$. | Osłona interpolacji (27.3) przy całkowitym $k\ge2$. |
| [XXIX](ALFA_XXIX.md), droga na kolejnej gałęzi, wniesienie pochodnych przed zwinięciem okręgu, (29.4) i znaki pierwszej wagi. | Zakres (29.1) dla skończonych sum. |
| [XXX](ALFA_XXX.md), gałąź (30.4), pochodna radialna, kąt karty oraz (30.8). [XXXI](ALFA_XXXI.md), dokładne momenty, spadek w (31.4) i błędy (31.8). | Przypadek $\varepsilon\to0$ przy $1<\lim p/q<2$. Szczególnie ważne jest rozdzielenie błędu względnego na krótkich wyjściach od osłony po normalizacji na pozostałej części. |
| [XXXII](ALFA_XXXII.md), odwrócenie po przedłużeniu (32.4), obrót promienia oraz kolejność wyboru $V,D,B_*$. | Powrót do wszystkich $t$ w (32.2) i granica 1. |
| [XXXIII](ALFA_XXXIII.md), obie możliwości dla $R_j$, odwrócenie bloku $A$ i rzędy w (33.6). | Dowód dolny przy niezerowej potędze niecałkowitej. Dotyczy też przypadków z zerem poprzedniego wrońskianu. |
| [XXXIV](ALFA_XXXIV.md), test Tody przy $k<1$, zmiana początku, zanik na obu pionach. [XXXV](ALFA_XXXV.md), zbieżność na pasach i pierwszy wyraz w zerze. | (34.2) potrzebne jest po obu stronach (34.1) i (35.1). Niezależny certyfikat (34.6) używa tylko §4 i ogólnych własności $SR_r$. |
| [XXXVI](ALFA_XXXVI.md), wyraz liniowy w (36.3), dwa zaokrąglenia w (36.6), kolejność wyboru długości pionów i przejście od (36.7) do (36.8). | Odwracalność macierzy odniesienia i współczynnik w (36.9). |
| [XXXVII](ALFA_XXXVII.md), znak przy obrocie obu brzegów, parabola dla $k=1/2$, deformacje zależne od $x$, jednostajność (37.6) przy zanikaniu przedziału. | Wariacja poza skokiem i jedna miara rzeczywista w (37.1). |
| [XXXVIII](ALFA_XXXVIII.md), znak odniesienia, błędy zależne od $p,\theta$ w (38.6), przejście do słabego znaku przy zerze, wspólne parametry w (38.9). | Minimum, pary rzędów i różnica minimów. Osobno sprawdzić arytmetykę całkowitą kongruencji w §6. |

**Odtwarzanie kontroli.** W katalogu tej strony uruchomić polecenia w Pythonie 3 bez opcji optymalizacji. Do pierwszych trzech potrzebne są mpmath i SymPy. Czwarty i szósty wymagają mpmath, siódmy SymPy. Piąty używa tylko liczb całkowitych. Ósmy korzysta z mpmath do zaproponowania mnożnika i sprawdza nierówności w arytmetyce całkowitej. Dziewiąty i dziesiąty wymagają mpmath. Dziesiąty importuje moduł ósmego.

~~~bash
python3 check_alfa_xviii.py
python3 check_alfa_xix_xxii.py
python3 check_alfa_xxiii_xxvi.py
python3 check_alfa_xxvii_xxix.py
python3 verify_alfa_xxvii_r100.py
python3 check_alfa_xxx_xxxii.py
python3 check_alfa_xxxiii_xxxv.py
python3 verify_alfa_xxxiv_r101.py
python3 check_alfa_xxxvi_xxxviii.py
python3 verify_alfa_xxxviii.py
~~~

Drugi skrypt sprawdza m.in. porównawczą krzywą skalarną $\Re C(A)=0$ dla $k=3/2,5/2$, całkę na promieniu, orientacje łączników na przykładzie meromorficznym, cztery skoki Airy'ego, model z dokładnymi momentami przy zerowych parametrach, współczynnik H3, 51 054 kombinacje zaokrągleń i przepływ (22.5) dla $i=1,\ldots,4$. Trzeci sprawdza orientacje i znaki, oszacowanie na przykładzie dwóch bliskich łuków, całkę (24.1), cztery zestawy parametrów dla (24.3) i (25.5), współczynniki (25.8) oraz odejmowanie wielomianu dla $\exp(-\exp(t^2))$ i cztery momenty na ukośnych półprostych dla jawnej transformaty. Są to kontrole rachunkowe. Nie dostarczają progu asymptotycznego ani certyfikatu znaków pełnej theta.

Czwarty skrypt porównuje (27.6) z rekurencją Taylora, sprawdza orientację i skalę (28.5) oraz przejście na drugi brzeg w (29.4). Dla przykładowych sum skończonych przy $r=2000,20000$ wąskie okno $h=0{,}35$ jeszcze nie oddziela pojedynczej częstotliwości. Przy $h=1$ kontrolowana jest już suma modułów pozostałych wkładów. To pokazuje ograniczenie prób wyznaczenia progu z samej asymptotyki. Piąty skrypt potwierdza 100 ścisłych zmian znaku w 101 punktach dla (27.8). Nie daje górnej granicy w tym rzędzie.

Szósty skrypt porównuje (30.4) z całką Stieltjesa, odtwarza poziomicę, kontroluje (30.8), drogę siodłową i oba przedłużenia. Siódmy sprawdza 27 tożsamości silniowych, 20 przykładów lokalnych z obiema możliwościami dla ostatniego niezerowego minoru oraz m.in. wymierne osłony z XXXV §2. Ósmy potwierdza nieosobliwość bloku rozmiaru 100 przy $m=198$ w (34.6).

Dziewiąty sprawdza rachunek luki, orientację skoku na modelu z oboma znakami i ze znikającym skokiem, parabolę, krzywiznę i parzystość. Dziesiąty weryfikuje pięć ujemnych podpisanych wyznaczników przy zerze z XXXVIII §6. Testy skończone nie weryfikują jednostajności granic.

<a name="koniec"></a>
## Kiedy kończymy

**Matematyczną część G07** zamykamy, gdy dla jawnie wskazanych klas potrafimy przejść od warunków na funkcję do następujących trzech wyników.

- [ ] Znamy współczynnik wzrostu $C_f$ i zakres parametrów, w którym obowiązuje.
- [ ] Mamy wspólne równanie lub rodzinę równań określających skalę i główny wyraz deficytu, z uzasadnieniem zmian skali.
- [ ] Niezależne dolne i górne oszacowania dają zgodny wynik dla rzeczywistego $m_f(r)$ z kontrolą reszty. Każda otwarta przesłanka jest wskazana przy zależnym od niej wniosku.

**Cały program** obejmuje także odtwarzalne przykłady z G08, audyt i formalizację z G09 oraz opracowanie z G10. Kolejny rekord liczbowy sam w sobie nie zamyka G07.

**Oddzielne projekty** to silna hipoteza dla dwóch składników i pełnej theta przy $\alpha=1$ oraz dodatniość $D(n,r)$ i RH. Ich rozwiązanie nie jest warunkiem ukończenia teorii deficytu. G11 w tym planie oznacza kolejność prac.

<a name="zrodla"></a>
<details>
<summary><strong>Wyniki kontrolne i źródła do audytu</strong></summary>

W PR #241 są plan, mapa oraz Alfy XVIII–XXXVIII z testami. Części do XVII włącznie są odrębnymi notatkami projektu.

| Źródło | Co odszukać |
|---|---|
| Regularizacja G00–G08 | G00.1, G02.1, G03.1 i G03.T, G04.1 i G04.3, G05-E1a i G05-E2. Poza theta przykład G08.1 daje $m_f(2)=1$. |
| Alfa II–VI | Alfa II, P7–P10, oraz III, rozdz. 1–9, zawierają argumenty dla pełnej sumy i pary przy $\alpha=1$, do audytu. Tabela VI obejmuje rzędy 1–81, w tym $m_\Phi(5)=1$. |
| Alfa VII–X | Przy $\alpha=1/2$ i $r=3$ para wymaga 4 całkowań, pełna suma 0. Przy $\alpha=3/2$ i $r=100$ odpowiednio 201 i 120. To obala wersję z różnicą do 2 dla wszystkich wykładników i rzędów. Przypadek $\alpha=1$ pozostaje osobnym pytaniem. |
| Alfa XI–XIV | W XIII §12 dla $\alpha=3/2$ potrzeba 35 składników do odtworzenia minimów 1–136 jedną sumą przy dwóch pierwszych wagach 1 i dalszych w $[0,2]$. Asymptotyczny koszt przy błędzie do 2 zależy od S1–S4. Koszt błędu 0 i 1 w ogólności pozostaje otwarty. |
| Alfa XV–XVI | XV.1 i XV §14 opisują klasę wieloczynnikową i testy poza theta. XVI rozdziela znaki przy zerze i we wnętrzu. |
| Alfa XVII §1–4 | Dla $g(r)=m_f(r)-b_r$, gdzie $b_r$ jest dolną granicą z początku półosi, H1–H2 dają $g(r)=O(\log r)$. Przy dodatkowym H3 dochodzi rozkład graniczny różnicy na skali $\log r$. |
| Alfa XVII §5–6 | Pełna suma przy $\alpha=3/2$. Minima 1–136 z XIII, 137–180 z XVI, 181–218 z XVII. Przy $r=214$ brzeg daje 269, minimum 286. Przy $r=218$ minimum wynosi 289. Dla $r=230$ wiadomo tylko, że potrzeba co najmniej 309 całkowań. |
| [Alfa XVIII](ALFA_XVIII.md) · [Testy](check_alfa_xviii.py) | §1 sprawdza model, §2 dwa obszary dodatniości, §§3–4 dają redukcję warunkową, §5 listę braków, §6 normalizację i początek konturu. |
| [XIX](ALFA_XIX.md) i [XX](ALFA_XX.md) | Dowody do audytu. Od pełnej transformaty do (20.1) bez obcięcia poszczególnych momentów i bez założenia odwracalności bloku $p-1$. |
| [XXI](ALFA_XXI.md) i [XXII](ALFA_XXII.md) · [Testy](check_alfa_xix_xxii.py) | Dla ustalonych połówek od $3/2$ projekt dowodu (21.1)–(21.2) oraz (22.1)–(22.2). Dla $k=3/2$ średnia różnica do rzędu $R$ wynosi według tego argumentu $(3Y/2)(\log R-\log\log R)+O(1)$. |
| [XXIII](ALFA_XXIII.md) i [XXIV](ALFA_XXIV.md) | Uzupełnienia analityczne do XX.2, (19.4) oraz podziału XXI §1. |
| [XXV](ALFA_XXV.md) i [XXVI](ALFA_XXVI.md) · [Testy](check_alfa_xxiii_xxvi.py) | Dwie podklasy G06. Różne mechanizmy górnej granicy. Dla $k=2$ przykład z jedną i dwiema wagami jest w XXVI §4. |
| [XXVII](ALFA_XXVII.md), [XXVIII](ALFA_XXVIII.md) i [XXIX](ALFA_XXIX.md) · [Testy](check_alfa_xxvii_xxix.py) | Dolna granica przez interpolację i zmiany znaku. [Świadek rzędu 100](verify_alfa_xxvii_r100.py) dotyczy jednej wagi przy $k=2$. |
| [XXX](ALFA_XXX.md), [XXXI](ALFA_XXXI.md) i [XXXII](ALFA_XXXII.md) · [Testy](check_alfa_xxx_xxxii.py) | Geometria dla $1<\lambda<2$ i współczynnik 1 dla pojedynczej wagi przy całkowitym $k\ge2$. |
| [XXXIII](ALFA_XXXIII.md), [XXXIV](ALFA_XXXIV.md) i [XXXV](ALFA_XXXV.md) · [Testy](check_alfa_xxxiii_xxxv.py) | Wyraz niecałkowity przy zerze. Współczynnik 2 dla (34.1), (35.1) i [certyfikat dla $r=101$](verify_alfa_xxxiv_r101.py). |
| [XXXVI](ALFA_XXXVI.md), [XXXVII](ALFA_XXXVII.md) i [XXXVIII](ALFA_XXXVIII.md) · [Testy](check_alfa_xxxvi_xxxviii.py) | Nadwyżka ponad $2r$, pary rzędów i porównanie theta. [Pięć świadków](verify_alfa_xxxviii.py) dla jednej wagi. |

**Punkt do kontroli.** W tabeli 1–218 jest 6 trójek na 22 maksymalne bloki powtórzeń. Warunkowa granica z XVII, tw. 3a, wynosi około 85%. Nie znamy rzędu, od którego błąd przybliżenia jest mały.

</details>

## Jak aktualizować tę stronę

Po kolejnym etapie zmień datę i wskazanie bieżącej pracy, odpowiedni wiersz tabeli oraz listę zadań. Przy wyniku podaj źródło, zakres i zależności. Jeśli wcześniejszy wniosek upadł, zapisz kontrprzykład i popraw status wniosków zależnych. Na początku strony wskaż najbliższy brakujący dowód lub test.
