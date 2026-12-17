# Alfa CXCII · druga poprawka przy obu znakach

17 grudnia 2026 · B · [Rozdzielenie](ALFA_CXC.md) · [Odzyskanie](ALFA_CXCI.md) · [Kontrola](check_alfa_cxcii.py)

**Projekt twierdzenia.** Przy (190.1), (91.5), $k_c=1-2/\pi\le k<1/2$ i wejściach analitycznych CLXXV obowiązują (175.1) i (175.2). Dla dodatnich współczynników w (185.1) wystarcza $0\le\gamma\le1$. Dla znaków mieszanych osłona dolna dotyczy momentów całych grup, funkcja ma być dodatnia. Dokładniej dla $T=\log r$, $W=\log T$, $J,b,M_d,c,\lambda_r$ z CLXXI i profilu $M$ z XCIX liczymy
$$
 H_r=\max(M,J),\quad Q_r=
 \begin{cases}
 \max(M_d,J+\Psi_+(\lambda_r)/W^2),&\lambda_r<1/2,\\
 H_r,&\lambda_r\ge1/2.
 \end{cases}
$$
Wówczas
$$
 E_r=\frac{kT}{2r}(m_f(r)-2r)=Q_r+o(H_r^2),
 \qquad E_r/H_r\longrightarrow1.\tag{192.1}
$$
Gdy $M\to0$, w miejsce $Q_r$ można wstawić $\max(M_d,(J^{-1}-\Psi_+(\lambda_r))^{-1})$. Progów $J$ i $b$ zawsze używamy dla pełnej funkcji.

## 1. Przeniesienie porównań

Przy $M\to m_0>0$ stosujemy XCIII i XCIX jak w CLXXV. Wystarcza tam błąd $o(1)$. Na pozostałych podciągach z $M\to0$ mamy $c\to0$ przez CXC. Przy $\lambda_r\to\lambda>0$, również nieskończonej, pierwsza usunięta grupa zaczyna się przy $u=T-Tc^{2k}$. Stąd w (77.5) jej koszt po normalizacji to co najwyżej $O(T^{C+2}\exp(-Tc^{2k}))=o(T^{-B})$ dla każdego stałego $B$, bo $Tc^{2k}/W\to\infty$. Zatem ta grupa osiąga maksimum po usuniętych z taką dokładnością przez monotoniczność $R_k$ na $[d,1]$. Przy $\lambda=0$ wystarczy osłona od góry z CLVIII §1 bez kosztu. Na zatrzymanej liście $u\le dT$ obowiązuje pierwsze porównanie CXC. W konsekwencji wszystkie skalarne przejścia z CLXXV do $H_r,Q_r$ pozostają w mocy.

Na zatrzymanych grupach stosujemy CXIX §1 i osłony kart §2 z rzeczywistymi kosztami, bez usuwania skoku pełnej funkcji na podstawie samego profilu. Odcięty kawałek na osi liczymy oddzielnie. W górnych granicach CLXIII i CLXXII wszystkie nowe osłony zewnętrzne dotyczą wartości bezwzględnych. Dopłata przy małych iloczynach wynosi $O(T)$ w logarytmie z (190.1) i (91.5). Przy dużych działa CLVI §3 z wielomianową osłoną XXXV. Skok szacujemy jak w CLVII, bo na rozważanych poziomach górnych $q\ge q_J$ z zapasem. W dolnej granicy od $M_d$ działa CLXXI §1. W późnym czasie składniki usunięte znikają na osi przed sumowaniem, a XCII–XCIII dla zatrzymanych grup dopuszczają oba znaki.

## 2. Dolna granica od końca

Dla $\lambda<c_{\rm v}$ stosujemy CLVII z dowolnym stałym parametrem pośrednim pomiędzy nimi. Przy pozostałych granicach w razie remisu do $o(W^{-2})$ lub $o(U^{-2})$ wystarcza (171.1). Jeśli po wyborze podciągu część zatrzymana wyraźnie przegrywa w tej skali, jej karty mają zapas z CLXXI §2 lub CLXXIV. Dla $\lambda>c_{\rm v}$ wybieramy dokładnie te same odcinki poziomów co tam. Przy skończonym $\lambda$ mamy $h>0$ i skok znika przez (38.2)–(38.3), a przy rosnącej skali używamy (172.1) i CLXXIV. W miejsce sumy dodatnich mas lub warunku na interferencję wstawiamy CXCI. Przy $\lambda=1/2$ najpierw wybieramy $h<\Psi(1/2)$ na rzeczywistej karcie z zapasem, dopiero po przejściu granicznym zbliżamy się do końca. Otrzymujemy (171.2) lub (174.1).

Pozostaje styk $\lambda=c_{\rm v}$. Przez [CLXXXIX](ALFA_CLXXXIX.md) istnieje pierwsza niecałkowita potęga $\beta t^\mu$, $\beta\ne0$. W CLXV §3 przy $h=-\gamma$ wybieramy $p=r$ lub $r-1$ tak, by $(-1)^{p+1}\beta\sin(\pi\mu)>0$. Na osi wszystkie usunięte wagi tłumimy przez CLXVIII §1. W skoku części zatrzymanej na krótkim odcinku długości $q^{-1/2}$ po początku cięcia wstawiamy pełną funkcję **po wyłączeniu** $e^{-qu\rho_{\rm cut}}$, gdzie $\rho_{\rm cut}=\theta/(1-\theta)$. Błąd w całce wewnętrznej to $O(\exp(-c_1 r^d))$ z $\Re Y\ge1/2$ i XXXV. Na zwartej karcie $u=v/b$ wokół maksimum wyraz główny tej całki to
$$
 (1+o(1))\beta\sin(\pi\mu)
 \frac{(T_0(1-\theta))^\mu\Gamma(1+\mu)}{(qu)^{1+\mu}}
$$
przez (37.6). Wyrazy całkowite nie mają skoku. Porównanie jest względne, także gdy obcięta suma sama miała wcześniejszą niecałkowitą potęgę. Dłuższy odcinek dla części zatrzymanej ma stratę z CXVIII §2 po tym samym wyłączeniu. Na pozostałych $v$ stosujemy lokalizację CLXV §3, z wielomianową osłoną prefaktora. W szczególności nie mnożymy błędu bezwzględnego z krótkiego odcinka przez niekontrolowaną dodatnią wysokość. Przy wyborze masy 2 i drugim czasie $z=3\gamma$ dostajemy oba znaki jak w CLXV. Wysyłamy $\gamma\downarrow0$. Wniosek wynika przez wybór podciągów jak w CLXXV.

## 3. Dlaczego same moduły nie wystarczają

Niech $u_1=4$, $u_{i+1}=u_i^2$, $A_i=e^{u_i}$. Do $e^{-Y}$ dodajemy pary
$$
 e^{-A_iY}-e^{-(A_i+\delta_i)Y}.
$$
Suma jest dodatnia, (91.5) zachodzi i każda para tworzy osobną grupę dla każdego z dwóch poniższych wyborów. W (78.2) współczynnik stały znika, następny to $\delta_i/A_i$. Mamy dokładnie $D_i=\log(A_i/\delta_i)$.

- Dla $\delta_i=\exp(-A_i)$ zachodzi (190.1). Wzdłuż $r_i=\lfloor\exp(u_i/\sigma_k)\rfloor$ otrzymujemy $E_{r_i}\to\mathcal C(k)>0$.
- Dla $\delta_i=\exp(-\exp(A_i))$ mamy $\Gamma=\infty$ z XCIX. Przy $k_c<k<1/2$ na tym samym ciągu $M=0$ od pewnego miejsca. Poprzednie grupy mają położenia zbiegające jednostajnie do zera, gdzie $R_k<0$, bieżąca ma koszt większy niż każda potęga $r_i$, następnych nie ma w profilu. Z CXIX dostajemy $E_{r_i}\sim J(r_i)\to0$.

W obydwu konstrukcjach moduły wszystkich surowych współczynników są równe 1. W drugiej pominięcie kosztów w (77.5) dałoby błędną dodatnią granicę. To przykład przeciw zastąpieniu warunku grupowego w metodzie przez rachunek z kosztami zerowymi. Nie wyklucza innego wzoru używającego pełnych kosztów.

**Granice wyniku.** Przypadek ogólnych kosztów w warstwie końcowej, większe liczności, wielomiany przy wagach oraz dokładny błąd rzędu $W/T$ poza CLVII wymagają osobnego argumentu. Projekt zależy m.in. od XX.2, XXIII, LIII i (101.2). Test sprawdza rachunki lokalne, bez weryfikacji tych wejść.
