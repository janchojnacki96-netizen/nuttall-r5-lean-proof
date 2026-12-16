# Ogólna teoria deficytu · stan badań

**16 grudnia 2026 · po [Alfie XXII](ALFA_XXII.md) · [Pełny plan G00–G11](README.md) · [PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241)**

> **G07 · pełna theta, ustalone $k=3/2,5/2,\ldots$**. [Alfa XXI](ALFA_XXI.md) zawiera projekt dowodu $m_f(r)=X(r)+O_k(1)$ oraz $2r-m_f(r)\sim (2+\pi(k-1))r/(k\log r)$. [Alfa XXII](ALFA_XXII.md) daje oszacowanie błędu testu brzegowego. H1–H3 mają teraz zapis argumentu dla tej klasy. Cały dowód wymaga niezależnego audytu. Nie znamy efektywnego progu na $r$. Dla $k=3/2$ certyfikaty minimów nadal kończą się na 218.
>
> **Najbliższy krok** to niezależny audyt [XX §3](ALFA_XX.md) w obu zastosowaniach. Zacząć od zgodności skoków i wyboru gałęzi na dolnym końcu oraz od osłony operatora Cauchy'ego przy $\chi\to0$. Potem sprawdzić [XIX §§3–6](ALFA_XIX.md) dla $a<0$ i [XXI §§2–4](ALFA_XXI.md) dla $\theta\to1$. [Lista i zależności](#audyt). Następny etap ogólnej teorii to porównanie klas.
>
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
| [G05](README.md#g05) Wzrost | Konstrukcje do audytu dają m.in. $m_f(r)=2r-2$ dla klasy szeregów z G05-E1a. Inne przykłady dają wzrost ponadliniowy lub brak granicy ilorazu. | Zweryfikować zgodność obu oszacowań w każdej klasie użytej w G07. |
| [G06](README.md#g06) Deformacje | Liniowa granica górna z G06.1 do audytu. Są kontrprzykłady do tezy, że para i pełna theta różnią się najwyżej o 2 całkowania dla każdego $\alpha$ i $r$. | Rozdzielić wyniki dla ustalonego $\alpha$, przedziałów parametrów i $\alpha(r)$. Sprawdzić zastosowania do theta. |
| **[G07](README.md#g07) Deficyt** | Równanie dla klasy wieloczynnikowej z XV. [XVIII](ALFA_XVIII.md)–[XXII](ALFA_XXII.md) zawierają projekt dowodu H1–H3, obustronne oszacowanie minimum i rozkład błędu brzegowego dla pełnej theta przy ustalonych połówkach od $3/2$. | Niezależny audyt. Porównanie klas i ich różnych skal. Nie przenosić wyniku na $k=1$ ani na parę. |
| [G08](README.md#g08) Minima | Certyfikaty dla theta i przykładów spoza niej. Dla $\alpha=3/2$ od 219 do 230 mamy tylko dolne granice. | Ujednolicić odtwarzanie certyfikatów i test zgodności z [R5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean). |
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
- [ ] **Niezależna weryfikacja XVIII–XXII.** Sprawdzić dowody na rzeczywistych drogach według listy niżej. Osobno zaznaczyć ewentualne poprawki i ich wpływ na każdy wniosek.
- [ ] **Porównanie klas.** Zestawić parametry, skalę i resztę z Alfą XV, przypadkiem Nuttalla oraz [projektem Sry #240](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/240). Dla Sry sprawdzić obie strony oszacowania z etapu 72 i zależności późniejszych poprawek.
- [ ] **Dokładniejsze statystyki.** Sprawdzić odrębne argumenty XVII dla częstości $g(r)=h$ i rozkładu wspólnego. Błąd z (22.1) jest za duży do ustalenia współczynnika przy $g(r)=0$.

<a name="audyt"></a>
## Zależności i niezależny audyt G07

Zaznaczenia powyżej dotyczą zapisania argumentów. Każdy z poniższych punktów wymaga kontroli wykraczającej poza test na skończonym przykładzie.

| Co sprawdzić | Gdzie to wpływa na wynik |
|---|---|
| XX.2, skoki w obu kartach, rzeczywistość, granice w węzłach i norma Cauchy'ego dla malejącej soczewki. Szczególnie $\chi\asymp a\to0$ i odzyskanie pierwszej kolumny w końcu obcięcia. | W XX.1 odwracalność macierzy pierwszej wagi. W XXI §4 odwracalność macierzy pełnej na skończonej drodze z prawej strony. Oba zastosowania są potrzebne do ustalenia znaku. |
| XIX (19.3)–(19.7) dla ujemnego $a$, pion w zerze, przesunięcie $\varepsilon^5$, zbieżność theta i oba poziome odcinki. XX §§1–2, spadek fazy i odległość od $\Sigma$. | Wariacja poza oknami w XVIII §3 i błąd po normalizacji w (20.1), także przy rosnącej amplitudzie. |
| XXI §§2–4, rozbicie na podciągi, analityczność pełnej wagi i wybór $V$ przed $M_0$ przy $\theta\to1$. | Znak zewnętrzny (21.3), dodatniość czynnika odniesienia oraz kierunek nierówności H2 i H3. |
| XVIII §§1–2, pochodne progu H1 oraz ścisłe znaki dla małych rozmiarów i na dalekim ogonie. XXI §6, kolejność wyboru stałych przy zaokrągleniu. | Obie strony (21.1) używają H1 i H2. Do (21.1) nie jest potrzebne H3. |
| XXII, tożsamość (22.5), cztery graniczne węzły, wspólny czas $t$ i kompletność maksimum $b_r$. | H3 wchodzi dopiero przy przejściu od (22.6) do (22.7) dla pełnego $b_r$. |

**Odtwarzanie kontroli.** W katalogu tej strony uruchomić obie komendy w Pythonie 3 z mpmath i SymPy, bez opcji optymalizacji.

~~~bash
python3 check_alfa_xviii.py
python3 check_alfa_xix_xxii.py
~~~

Drugi skrypt sprawdza m.in. porównawczą krzywą skalarną $\Re C(A)=0$ dla $k=3/2,5/2$, całkę na promieniu, orientacje łączników na przykładzie meromorficznym, cztery skoki Airy'ego, model z dokładnymi momentami przy zerowych parametrach, współczynnik H3, 51 054 kombinacje zaokrągleń i przepływ (22.5) dla $i=1,\ldots,4$. Są to kontrole rachunkowe. Nie dostarczają progu asymptotycznego ani certyfikatu znaków pełnej theta.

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

W PR #241 są plan, mapa oraz Alfy XVIII–XXII z testami. Części do XVII włącznie są odrębnymi notatkami projektu.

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

**Punkt do kontroli.** W tabeli 1–218 jest 6 trójek na 22 maksymalne bloki powtórzeń. Warunkowa granica z XVII, tw. 3a, wynosi około 85%. Nie znamy rzędu, od którego błąd przybliżenia jest mały.

</details>

## Jak aktualizować tę stronę

Po kolejnym etapie zmień datę i wskazanie bieżącej pracy, odpowiedni wiersz tabeli oraz listę zadań. Przy wyniku podaj źródło, zakres i zależności. Jeśli wcześniejszy wniosek upadł, zapisz kontrprzykład i popraw status wniosków zależnych. Na początku strony wskaż najbliższy brakujący dowód lub test.
