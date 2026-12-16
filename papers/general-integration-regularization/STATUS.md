# Ogólna teoria deficytu · stan badań

**16 grudnia 2026 · po [Alfie XVIII](ALFA_XVIII.md) · [Pełny plan G00–G11](README.md) · [PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241)**

> **Teraz pracujemy nad G07.** Dla pełnej theta przy $\alpha=3/2$ znamy minima do rzędu 218. Dla dowolnie dużych rzędów wynik pozostaje warunkowy.
>
> **Najbliższy krok** po [Alfie XVIII](ALFA_XVIII.md) to oszacowanie reszty po odjęciu dwóch pomocniczych transformat, zwłaszcza na łączniku i dalszych pionach. Rachunek progu H1 jest zapisany. Dla H2–H3 otwarta pozostaje weryfikacja rzeczywistej macierzy theta.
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
| **[G07](README.md#g07) Deficyt** | Równanie dla klasy wieloczynnikowej z XV. W [XVIII](ALFA_XVIII.md) mamy H1 dla modelu, dwa zakresy H2 i wspólny lemat dla H2–H3. Dowody do audytu. | Sprawdzić pozostałe zakresy H2, jądro i resztę na konturach dla H2–H3, następnie oszacować błąd minimum i porównać klasy. |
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
- [ ] **H2 i H3 — jądro i miara.** Sprawdzić trzy wejścia z XVIII §3 dla pełnej sumy. W szczególności wykazać odwracalność macierzy pomocniczej i objąć osłoną resztę drogi poza dwoma siodłami.
- [ ] **H2 — pozostałe rozmiary.** Wykluczyć zera przy $2\eta\le p/q\le1$ oraz przy $q<p\le r$ i $\theta\ge\theta_0$ poza obszarami z §2. Ustalić znak czynnika odniesienia.
- [ ] **Obie strony oszacowania.** Dla tej samej funkcji i tych samych rzędów połączyć ujemny punkt na niższym poziomie z ochroną wszystkich wymaganych znaków na wyższym. Podać błąd po przejściu do całkowitego minimum.
- [ ] **Porównanie klas.** Zestawić parametry, skalę i resztę z Alfą XV, przypadkiem Nuttalla oraz [projektem Sry #240](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/240). Dla Sry sprawdzić obie strony oszacowania z etapu 72 i zależności późniejszych poprawek.
- [ ] **H3 — pełny rozkład błędu.** Zweryfikować wejścia przy $t=0$ na zakresie poziomów szerokości rzędu $\log p$ i dodatniość czynnika odniesienia. Wystarczy kontrola do amplitudy 550. Szerszy zakres z XVIII §4 pozostaje warunkowym wzmocnieniem.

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

W PR #241 są plan, mapa oraz Alfa XVIII z testami. Części do XVII włącznie są odrębnymi notatkami projektu.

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

**Punkt do kontroli.** W tabeli 1–218 jest 6 trójek na 22 maksymalne bloki powtórzeń. Warunkowa granica z XVII, tw. 3a, wynosi około 85%. Nie znamy rzędu, od którego błąd przybliżenia jest mały.

</details>

## Jak aktualizować tę stronę

Po kolejnym etapie zmień datę i wskazanie bieżącej pracy, odpowiedni wiersz tabeli oraz listę zadań. Przy wyniku podaj źródło, zakres i zależności. Jeśli wcześniejszy wniosek upadł, zapisz kontrprzykład i popraw status wniosków zależnych. Na początku strony wskaż najbliższy brakujący dowód lub test.
