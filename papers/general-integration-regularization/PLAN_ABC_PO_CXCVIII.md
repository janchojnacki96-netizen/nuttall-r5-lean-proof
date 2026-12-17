# Plan szczegółowy B

17 grudnia 2026 · [Stan G07](STATUS.md) · [Archiwum A](ARCHIWUM_A.md) · [Dyskusja i wyniki C](DYSKUSJA_C.md)

**B1–B8 opracowane warunkowo.** Zakończono projekt argumentu w podanych klasach. Do niezależnego audytu pozostają zwłaszcza nowa droga w [CCXLVIII §2](ALFA_CCXLVIII.md) i jednoczesny wybór progów w [CCXLIX §2](ALFA_CCXLIX.md). C4 i C5 pozostają w dyskusji do przyszłej pracy.

Chcemy ustalić, o ile minimalna liczba całkowań $m_f(r)$ odbiega od $2r$, gdy pierwsza poprawka staje się mała. W rozważanej klasie poprawka może zwiększać liczbę potrzebnych całkowań. Oznaczamy $T=\log r$, $W=\log T$ i $E_r=kT(m_f(r)-2r)/(2r)$.

## Wynik

W klasie (190.1) używamy [wzoru (192.1)](ALFA_CXCII.md). Przy różnych kosztach, $M_d,c\to0$ i (91.5) stosujemy [wzór (249.1)](ALFA_CCXLIX.md). Dla każdej grupy liczymy próg po uwzględnieniu kosztu i porównujemy go ze skokiem i częścią wewnętrzną. [Test rachunków](check_alfa_ccl.py) nie sprawdza deformacji ani błędów macierzowych.

## Zakres ośmiu etapów

- [x] **B1. Odtworzyć (192.1) w obecnej klasie.** Po [kontroli macierzy](ALFA_CCXVII.md) sprawdzić trzy lokalne postacie (190.2), odwracalność jakobianu progów, (190.3) oraz odzyskanie amplitudy (191.2). Sprawdzić, czy zaokrąglenie poziomu i rozmiaru zachowuje oba znaki.
  - [CCXXIII §§1–4](ALFA_CCXXIII.md) i [CCXVII](ALFA_CCXVII.md) dają kontrolę w klasie wyjściowej przy wcześniejszych wejściach analitycznych.

- [x] **B2. Ustalić, kiedy koszt zmienia wynik.** Dla każdej grupy porównać $D_i$ ze skalą działania $L_r$ z [CXC](ALFA_CXC.md). Oddzielić iloraz zanikający, skończony dodatni i rosnący do nieskończoności. Wskazać, które grupy można odrzucić z błędem $o(H_r^2)$.
  - [CCXLVIII](ALFA_CCXLVIII.md) i [CCXLIX §1, §3](ALFA_CCXLIX.md) porównują cenę każdej grupy także przy $\xi\to0$. Wymagają $M_d,c\to0$ poza (190.1).

- [x] **B3. Wyprowadzić próg dla dużego kosztu.** Zacząć od jednej grupy z $D_i/L_r\to b>0$. Rozwiązać równanie wysokości z kosztem i wykazać górną oraz dolną granicę. Uwzględnić przypadek, w którym rozwiązanie opuszcza dopuszczalny przedział czasu.
  - [CCXI](ALFA_CCXI.md), [CCXII](ALFA_CCXII.md) i [CCXXIII §4](ALFA_CCXXIII.md) obejmują dodatni koszt względny, wyjście poza czas dodatni, remis i styczność.

- [x] **B4. Połączyć konkurujące grupy.** Dla dwóch, potem rosnącej liczby grup, wybrać zwycięzcę po odjęciu kosztu. Dla prawie równych progów kontrolować sumę przed użyciem wartości bezwzględnej. Sprawdzić obie pary z CXCII §3 i przypadek zmiany zwycięzcy.
  - [CCXLVII §§1–2](ALFA_CCXLVII.md) sprawdza (220.2), (220.4). [CCXLIX §§2–3](ALFA_CCXLIX.md) rozdziela konkurentów na jednej osi czasu. Obie pary CXCII sprawdza [CCXXIV §3](ALFA_CCXXIV.md).

- [x] **B5. Dopuścić wielomiany przy wagach.** Najpierw stopień 1, potem 2 i dowolny wspólnie ograniczony stopień z [XXXV](ALFA_XXXV.md). Włączyć zera wielomianu w siodle, zmianę prefaktora pierwszej wagi i możliwość znikania początkowych momentów. Sprawdzić, które kroki wymagają (91.5).
  - [CCXLVII §3](ALFA_CCXLVII.md) przenosi koszt i odzyskanie na stopnie 1, 2 i stałe ograniczenie stopnia. Skok wymaga ponownego wyznaczenia.

- [x] **B6. Rozszerzyć liczność.** Porównać [koszt interpolacji bloków](ALFA_CCV.md) i [koszt odzyskania masy ogona](ALFA_CCXXVI.md) z dokładnością wymaganą w B. Osobno oszacować liczbę konkurujących par, koszt odzyskania amplitudy i błąd sumowania. Uzasadnić osobno przejście od błędu $o(1)$ do $o(H_r^2)$.
  - [CCL §1](ALFA_CCL.md) daje wystarczający wykładnik (250.1) przy (190.1). Dla ogólnych cen z (249.1) zachowujemy (91.5).

- [x] **B7. Sprawdzić wszystkie przejścia.** Zbadać $\lambda_r\to0$, $c_{\rm v}$, $1/2$, pozostałe dodatnie granice oraz $\infty$. Na każdym przejściu objąć podejście z obu stron, remis z częścią wewnętrzną i parametr $k=k_c$. Podać jedną regułę wyboru właściwego wzoru także dla ciągów oscylujących.
  - [CCXLIX](ALFA_CCXLIX.md) podaje jeden wybór przy zmianie skali, remisie oraz oscylacjach. Przy (190.1) zachowujemy także [CCXXIII §4](ALFA_CCXXIII.md).

- [x] **B8. Ustalić ostrość i wyznaczyć przedział dla minimum.** Dla każdej klasy podać pierwszy niezerowy wyraz i resztę. Sprawdzić, kiedy da się uzyskać $O(W/T)$ dla właściwego profilu. Przeliczyć błąd $E_r$ na przedział dla $m_f(r)$ przez mnożnik $2r/(kT)$. Wskazać, czy przedział jest efektywny i ile liczb całkowitych pozostawia.
  - [CCL §2](ALFA_CCL.md) rozdziela reszty, podaje liczbę kandydatów przy znanym błędzie oraz ograniczenia efektywności.
