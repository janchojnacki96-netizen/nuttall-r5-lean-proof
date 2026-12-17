# Plan szczegółowy B

17 grudnia 2026 · [Stan G07](STATUS.md) · [Archiwum A](ARCHIWUM_A.md) · [Dyskusja i wyniki C](DYSKUSJA_C.md)

**Pozostaje 6 zadań w B.** B1 i B3 opracowano warunkowo. C4 i C5 odkładamy do dyskusji w przyszłej pracy.

Chcemy ustalić, o ile minimalna liczba całkowań $m_f(r)$ odbiega od $2r$, gdy pierwsza poprawka staje się mała. W rozważanej klasie poprawka może zwiększać liczbę potrzebnych całkowań. Oznaczamy $T=\log r$, $W=\log T$ i $E_r=kT(m_f(r)-2r)/(2r)$.

## Kolejność prac

1. **B4 i B2.** Sprawdzić (220.2) i (220.4) dla pełnej fazy. Ustalić wpływ osłabienia grup przy $\xi\to0$.
2. **B5 i B6.** Dopuścić wielomiany, zaczynając od stopnia 1, oraz większą liczbę składników.
3. **B7 i B8.** Sprawdzić przejścia między przypadkami i przeliczyć dokładność na przedział dla minimum.

## B · Co zostaje, gdy główna poprawka zanika

**Punkt wyjścia.** [CXCII](ALFA_CXCII.md) proponuje $E_r=Q_r+o(H_r^2)$ przy $k_c=1-2/\pi\le k<1/2$, rzadkich wagach (91.5) i koszcie grupy (190.1). $H_r=\max(M,J)$ łączy profil wag i próg skoku. Sam moduł współczynnika nie określa kosztu po kasowaniu.

- [x] **B1. Odtworzyć (192.1) w obecnej klasie.** Po [kontroli macierzy](ALFA_CCXVII.md) sprawdzić trzy lokalne postacie (190.2), odwracalność jakobianu progów, (190.3) oraz odzyskanie amplitudy (191.2). Sprawdzić, czy zaokrąglenie poziomu i rozmiaru zachowuje oba znaki.
  - **Kontrola wewnętrzna.** [CCXXIII §§1–4](ALFA_CCXXIII.md) odtwarza (190.2), (190.3), (191.2) i znaki dla jednej pary całkowitej, pod założeniami skalarnymi B1. Przy dodatnim profilu potrzebna dokładność to $o(1)$.
- [ ] **B2. Ustalić, kiedy koszt zmienia wynik.** Dla każdej grupy porównać $D_i$ ze skalą działania $L_r$ z [CXC](ALFA_CXC.md). Oddzielić iloraz zanikający, skończony dodatni i rosnący do nieskończoności. Wskazać, które grupy można odrzucić z błędem $o(H_r^2)$.
  - **Częściowo.** [CCXI](ALFA_CCXI.md) porównuje koszty na obu skalach. [CCXIII](ALFA_CCXIII.md) daje (213.1) oraz przykład, gdy nawet $D_i/L_r\to\infty$ nie usuwa grupy. Pozostaje m.in. strefa $\xi\to0$ poza (152.1).
- [x] **B3. Wyprowadzić próg dla dużego kosztu.** Zacząć od jednej grupy z $D_i/L_r\to b>0$. Rozwiązać równanie wysokości z kosztem i wykazać górną oraz dolną granicę. Uwzględnić przypadek, w którym rozwiązanie opuszcza dopuszczalny przedział czasu.
  - **Wynik warunkowy.** [CCXXIII §4](ALFA_CCXXIII.md) z [CCXI](ALFA_CCXI.md) i [CCXII](ALFA_CCXII.md) obejmuje jedną grupę przy $M_d,c\to0$, $\delta_i\to\delta\in(0,\infty)$ w obu skalach, w tym wyjście poza czas dodatni, remis i styczność w $\ell=1$.
- [ ] **B4. Połączyć konkurujące grupy.** Dla dwóch, potem rosnącej liczby grup, wybrać zwycięzcę po odjęciu kosztu. Dla prawie równych progów kontrolować sumę przed użyciem wartości bezwzględnej. Sprawdzić obie pary z CXCII §3 i przypadek zmiany zwycięzcy.
  - **Projekt do kontroli.** [CCXIX](ALFA_CCXIX.md) daje rozdzielenie progów przed granicą zbiorów, [CCXX](ALFA_CCXX.md) dobiera fazę przy stałym module i proponuje (220.1) również dla CCXI §4. [Test](check_alfa_ccxx.py) dotyczy modelu. [CCXXIV §3](ALFA_CCXXIV.md) porównuje obie pary CXCII.
  - **Częściowo.** [CCXI §§2–4](ALFA_CCXI.md) i [CCXII](ALFA_CCXII.md) obejmują skończoną liczbę konkurentów oraz wskazane rosnące listy. Przypadek bez regularnych czasów wymaga dodatkowego argumentu z CCXIX–CCXX. [Test](check_alfa_ccxiii.py) obejmuje zmianę zwycięzcy i siatki z CCXI §4.
- [ ] **B5. Dopuścić wielomiany przy wagach.** Najpierw stopień 1, potem 2 i dowolny wspólnie ograniczony stopień z [XXXV](ALFA_XXXV.md). Włączyć zera wielomianu w siodle, zmianę prefaktora pierwszej wagi i możliwość znikania początkowych momentów. Sprawdzić, które kroki wymagają (91.5).
- [ ] **B6. Rozszerzyć liczność.** Porównać [koszt interpolacji bloków](ALFA_CCV.md) i [koszt odzyskania masy ogona](ALFA_CCXXVI.md) z dokładnością wymaganą w B. Osobno oszacować liczbę konkurujących par, koszt odzyskania amplitudy i błąd sumowania. Uzasadnić osobno przejście od błędu $o(1)$ do $o(H_r^2)$.
- [ ] **B7. Sprawdzić wszystkie przejścia.** Zbadać $\lambda_r\to0$, $c_{\rm v}$, $1/2$, pozostałe dodatnie granice oraz $\infty$. Na każdym przejściu objąć podejście z obu stron, remis z częścią wewnętrzną i parametr $k=k_c$. Podać jedną regułę wyboru właściwego wzoru także dla ciągów oscylujących.
  - **Kontrola dla (190.1).** [CCXXIII §4](ALFA_CCXXIII.md) obejmuje wszystkie granice $\lambda_r$ i oscylacje tej klasy, w tym $k=k_c$. Poza nią obowiązują ograniczenia B2 i B4.
  - **Częściowo.** Przy $c\to0$ i ograniczonej skali z regularnymi czasami działa jeden wzór (211.1) także po obu stronach $1/2$. Przy rosnącej skali (213.2) wymaga dodatkowych warunków.
- [ ] **B8. Ustalić ostrość i wyznaczyć przedział dla minimum.** Dla każdej klasy podać pierwszy niezerowy wyraz i resztę. Sprawdzić, kiedy da się uzyskać $O(W/T)$ dla właściwego profilu. Przeliczyć błąd $E_r$ na przedział dla $m_f(r)$ przez mnożnik $2r/(kT)$. Wskazać, czy przedział jest efektywny i ile liczb całkowitych pozostawia.
  - **Częściowo.** [CCXIII §§1,3](ALFA_CCXIII.md) daje (213.1) przy stałym zapasie i przeliczenie reszty na minimum. Nie wyznacza efektywnego rzędu początkowego.

**Koniec B.** W każdej objętej klasie znamy właściwą skalę również przy zanikającym profilu. Mamy zgodne oszacowania obu stron oraz uzasadnione przejścia między przypadkami. Samo $E_r/H_r\to1$ nie rozstrzyga drugiej poprawki ani zaokrąglenia.
