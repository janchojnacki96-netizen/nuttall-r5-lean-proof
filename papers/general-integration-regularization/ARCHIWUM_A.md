# Tor A · archiwum wyników o głównej poprawce

17 grudnia 2026 · [Plan szczegółowy B i C](PLAN_ABC_PO_CXCVIII.md) · [Stan G07](STATUS.md) · [Klasy i wyjątki](ALFA_CCXXIV.md)

**8 z 8 etapów opracowanych w zakresie planu.** To zamknięcie wewnętrzne. Wnioski asymptotyczne o minimum są warunkowe względem wymienionych w pracach oszacowań skalarnych, macierzowych i konturowych. Nie przeszły niezależnej recenzji.

Dla liczby całkowań $m_f(r)$ wymaganej do rozmiaru $r$ badamy $E_r=k\log r\,(m_f(r)-2r)/(2r)$. W ostatnim zadaniu rozstrzygnięcie dla $0<k<1/2$ i $f_s(t)=\sum_{j\ge1}\exp(-j^s e^{t^k})$, $0<s<1$, ma postać
$$
 \lim_{r\to\infty} E_r=\mathcal M_k(s)=\max\{0,R_k(\min(s,\sigma_k))\}.
$$
Funkcję $R_k$ i położenie jej maksimum $\sigma_k$ określają [(77.3)–(77.4)](ALFA_LXXVII.md). Przy $s<\sigma_k$ na tych samych wagach można uzyskać dowolną granicę od $\mathcal M_k(s)$ do $\mathcal C(k)=R_k(\sigma_k)$, zwiększając współczynniki według (227.2) o dowolnie małej sumie przyrostów. W każdym z tych przykładów $m_f(r)/r\to2$.

## Wyniki ośmiu etapów

**Punkt wyjścia.** [CLXXVI](ALFA_CLXXVI.md) definiuje koszt bloku po kasowaniu. [CLXXXVIII](ALFA_CLXXXVIII.md) zawiera projekt argumentu dla trwałego remisu. [CXCIII](ALFA_CXCIII.md) dowodzi istnienia niecałkowitej potęgi przy $n(X)=o(X)$ i $2k\notin\mathbb Z$. Przejście do (193.3) korzysta z wcześniejszej analizy.

- [x] **A1. Sprawdzić podstawy macierzowe A i B.** Dla [XX.2](ALFA_XX.md), [XXIII](ALFA_XXIII.md), [LIII](ALFA_LIII.md) i [(101.2)](ALFA_CI.md) wypisać dopuszczalne rozmiary, parametry, kontury i stałe. Porównać je z rzeczywiście używanymi zakresami. Wynikiem ma być tabela każdej używanej nierówności i niezależna weryfikacja jej dowodu albo wskazanie luki.
  - **Kontrola wewnętrzna.** [CCXVII §§1–4](ALFA_CCXVII.md) zestawia zakresy, ponawia rachunek odwracalności, lokalnej deformacji, błędu i daje (217.1) dla argumentów rzędu $1/b,1/c$. Założenia skalarne są wypisane osobno.
- [x] **A2. Zweryfikować koszt bloku.** Sprawdzić (176.2)–(176.4) dla węzłów wielokrotnych i bardzo bliskich wag. Wykazać, że koszt interpolacji w logarytmie wynosi $o(r/T)$ także po przesunięciu dróg. Odzyskać moment wybranego bloku przy wyzerowaniu pozostałych.
  - **Wynik.** [CCV §§1–3](ALFA_CCV.md) daje (205.1)–(205.2) z jawną zależnością od sumy logarytmów. Test obejmuje przesunięcia $10^{-90}$ i powtarzane węzły.
- [x] **A3. Sprawdzić trwały remis.** Przejść przez [CLXXXVI](ALFA_CLXXXVI.md)–[CLXXXVIII](ALFA_CLXXXVIII.md). Skontrolować kolejność wyboru promieni, zmianę poziomu o pół kroku i dwa czasy przy tym samym rozmiarze. W fazie bliskiej $\pi$ wykazać, że reszta po uwzględnieniu interakcji nie wyczerpuje zapasu rzędu $\beta^2$.
  - **Kontrola wewnętrzna.** [CCXVIII §§1–3](ALFA_CCXVIII.md) porządkuje oba promienie, daje (218.2) z czynnikiem normy wnętrza i kontroluje oba znaki po zaokrągleniu tej samej pary.
- [x] **A4. Domknąć obecny zakres.** Zestawić górne i dolne oszacowanie dla granicy powyżej $B_k$, na dodatnim brzegu i przy zerze. Sprawdzić, że wybór dopuszczalnych cięć nie zmienia wyniku o więcej niż $o(1)$. Zapisać jedno twierdzenie dla $0<k<1/2$ z rozróżnieniem (176.1), (35.2) i (193.1).
  - **Twierdzenie warunkowe.** [CCXVIII §4](ALFA_CCXVIII.md) składa trzy zakresy w (218.1), z [CCVII §3](ALFA_CCVII.md) dla cięć i [CCVI](ALFA_CCVI.md) przy zerze. Zależności analityczne pozostają jawne.
- [x] **A5. Zbadać zerowy profil poza (193.1).** Zacząć od $a_j=j$ i $a_j=j/\log(j+1)$, które przekraczają próg liczności z CXCIII, ale spełniają (176.1). Dla wymiernego $k$ sprawdzić, czy brak (35.2) jest możliwy. Jeśli tak, poszukać dolnego oszacowania bez używania skoku lub wskazać funkcję naruszającą wzór.
  - **Wynik.** [CCVI](ALFA_CCVI.md) dowodzi (206.1). Jeśli granica dolna profilu jest mniejsza od pełnego maksimum, brak (35.2) jest niemożliwy. Obejmuje to oba przykłady i każdy zerowy profil z (176.1). Poza pytaniem A5 pozostaje możliwość braku (35.2) przy pełnym maksimum.
- [x] **A6. Zbadać większą gęstość poza (176.1).** Rozróżnić dużą liczbę rozproszonych wag i koncentrację w jednym bloku. Dla $a_j=j^\delta$, $0<\delta<1$, oszacować osobno koszty interpolacji i odzyskania momentu oraz rozstrzygnąć, czy wystarcza dotychczasowy profil.
  - **Przeszkoda i skupiska.** [CCV §4](ALFA_CCV.md) wyklucza projekcję dowolnych danych o dotychczasowym koszcie. [CCXIV](ALFA_CCXIV.md) obejmuje skupiska (214.2) o dowolnym wykładniku liczności i rozproszone $j^\delta$ dla $\delta\ge\sigma_k$ przy współczynnikach 1.
  - **Gęsty ogon.** [CCXV](ALFA_CCXV.md) i [CCXVI](ALFA_CCXVI.md) wyodrębniają jeden funkcjonał. [CCXXV](ALFA_CCXXV.md) uzasadnia (216.2) w normie na testach i kontroluje zmianę czasu. [CCXXVI](ALFA_CCXXVI.md) daje koszt $O(R(\log T)^2/T)=o(R)$ w logarytmie zarówno dla interpolacji, jak i dla odzyskania masy przy ustalonym zapasie. Tutaj $T=\log q$, $R=q/T$. Otrzymujemy warunkowo (226.1).
  - **Rozstrzygnięcie o profilu.** [CCXXVII](ALFA_CCXXVII.md) daje na tej samej siatce (227.1) z dowolnie małą sumą zmian współczynników. Każdy zajęty blok nadal ma zerowy koszt z (176.3). Poza (176.1) ten pomiar nie wystarcza. [Test ogona](check_alfa_ccxvi.py) oraz [test dróg i profili](check_alfa_ccxxv.py) sprawdzają wybrane obliczenia.
- [x] **A7. Rozstrzygnąć istnienie granicy.** Dla bloków zależnych od $r$ przełożyć [kryterium (134.4)](ALFA_CXXXIV.md) na warunek na wagi i koszty. Uzasadnić konieczność i wystarczalność. Przy braku granicy podać regułę dla granicy dolnej i górnej oraz przykład dwóch różnych podciągów.
  - **Wynik.** [CCVII](ALFA_CCVII.md) daje stałą listę (207.2) dla pełnego ciągu z (176.1). [CCVIII](ALFA_CCVIII.md) wyznacza obie granice profilu przez (208.1), daje równoważność (208.2) i dwa podciągi. Przeniesienie na $E_r$ wymaga A4.
- [x] **A8. Zamknąć klasyfikację A.** Opublikować tabelę klas, wzorów i wyjątków. Odtworzyć przypadek theta z LIV, przykład znoszących się par i przykład bez granicy. Dla każdej klasy rozdzielić granicę $m_f(r)/r$ od granicy $E_r$.
  - **Tabela i wynik o profilu.** [CCXXIV](ALFA_CCXXIV.md) oddziela obie granice, odtwarza theta i pary oraz realizuje każdy przedział $[L,H]\subset[B_k,\mathcal C(k)]$ w (207.1). Tabela zawiera też oba przypadki z (226.1) i rodzinę (227.2).

## Zakres odbioru

W każdym z ośmiu zadań zapisano wynik dla wskazanej klasy. Zestawienie wzorów i wyłączeń zawiera [tabela CCXXIV](ALFA_CCXXIV.md). Wyniki o samym profilu trzeba odróżniać od przeniesienia ich na minimum. Do niezależnej kontroli pozostają szczególnie XX.2, XXIII, osłony przy końcach, LIII i LXXIX oraz ich zastosowania w [rejestrze audytu](STATUS.md#kolejnosc). Wnioski nie dotyczą dowolnych gęstych szeregów, nie podają efektywnego rzędu początkowego i nie są formalizacją w Lean.
