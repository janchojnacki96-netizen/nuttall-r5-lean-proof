# Alfa CLXIII · górna granica w całej warstwie o ograniczonej skali

17 grudnia 2026 · B · [Daleki pion](ALFA_CLVI.md) · [Błąd profilu](ALFA_CLVIII.md) · [Test](check_alfa_clvi.py)

Zachowujemy przesłanki CLVII, teraz z **dowolnym stałym** $\lambda>0$ w (156.1). Badamy wszystkie grupy z $Z_i\le\lambda s_J^2$, bez żadnego warunku na ich koszt. Pozostałe założenia o grupach na $u_i>dT$ są jak w CLVII. Niech
$$
 \Psi(\lambda)=
 \begin{cases}
 2-\log a-2/a,\quad a=(1+\sqrt{1-2\lambda})/\lambda,
       &0<\lambda<1/2,\\
 1+\tfrac12\log(\lambda/2),&\lambda\ge1/2 .
 \end{cases}
$$
**Projekt osłony.** Mamy
$$
 E_r\le\max\left(M_d(r),J(r)+
 \frac{\max(0,\Psi(\lambda))}{W^2}\right)+o(W^{-2}).\tag{163.1}
$$
Dla $\lambda<c_{\rm v}$ mocniejszy jest CLVII. Przy $\lambda\ge c_{\rm v}$ z tej osłony nie wynika odpowiadająca jej granica dolna.

## 1. Optymalizacja po wszystkich pionach

Dla $a>0$ i $z=1+v^2\ge1$ połóżmy
$$
 P_\lambda(a,z)=1-\log a-\tfrac12\log z-\frac1{az}+\frac{a\lambda}{2}.
$$
Jest to koszt po podzieleniu wykładnika z CLVI przez $2s_J$ i użyciu $x\le(\lambda+o(1))s_J^2$. Maksimum po $z$ wypada w $\max(1,2/a)$, zatem
$$
 \sup_{z\ge1}P_\lambda(a,z)=
 \begin{cases}
 \tfrac12-\tfrac12\log(2a)+a\lambda/2,&0<a\le2,\\
 1-\log a-1/a+a\lambda/2,&a\ge2.
 \end{cases}
$$
Na pierwszej części minimum bez ograniczenia jest w $1/\lambda$, na drugiej pochodna to $\lambda/2-(a-1)/a^2$, rosnąca dla $a>2$. Pochodne zgadzają się w 2. Stąd minimum całej funkcji to $\Psi(\lambda)$ i jej jedyne zero leży w $c_{\rm v}$. Dla $0<\lambda<1/2$ mamy $\Psi(\lambda)<L_\lambda$ z CLVIII. Dla optymalnego $a>2$ różnica wynosi
$$
 L_\lambda-\Psi(\lambda)
 =-1+2/a+\tfrac12\log(a-1).
$$
Jej pochodna po $a$ jest $(a-2)^2/(2a^2(a-1))>0$, a wartość w 2 jest zerowa.

## 2. Koszt podniesienia poziomu

Ustalmy $h>\max(0,\Psi(\lambda))$ i wybierzmy
$$
 q=\left\lceil r+\frac r{kT}\left(\max(M_d,J+h/W^2)+W^{-3}\right)\right\rceil .
$$
Dla $p\le r$ w pasie (36.1) mamy
$$
 s\ge s_J+\frac{h+o(1)}{kTW^2}.
$$
Wynika to z monotoniczności $1-r/q$ w $q$ i porównania najpierw z poziomem wyznaczonym przez samo $J+h/W^2$. Na pionie $U=a/s_J$ zmiana w $-2s\log U$ po podzieleniu przez $2s_J$ daje co najwyżej $-h+o(1)$, bo $\log U\sim W$. Pozostała część $-s\log z$ tylko poprawia wynik. Reszta w (36.3) jest $o(s_J)$, a mały zakres $A_iY\le rT^4$ nadal daje $\theta,x\le(\lambda+o(1))s_J^2$. Wybieramy optymalne $a$. Można zachować $-\eta\log z$ dla całkowalności z pewnym małym $\eta>0$ w skali $2s_J$. Istotnie maksimum $P_\lambda+\eta\log z$ jest ciągłe w $\eta$ przy zerze, bo dla $\eta\le1/4$ do maksimum wystarcza jeden zwarty przedział. Pozostaje stały zapas $h-\Psi(\lambda)$ pomniejszony najwyżej o połowę. Większe iloczyny obsługuje CLVI §3.

Resztę ogona i skok traktujemy jak w CLVII. Na zatrzymanej liście $C_r(q)-P_r(q)\ge W^{-3}-O(W/T)$ przez CXIX §1. To więcej niż $r^{-\delta}$ w CXIX §2. Także $q-q_J\gg r^{1-\delta}/T$. Górny argument z tego paragrafu daje $m_f(r)\le2q$. Biorąc granicę górną po pomnożeniu różnicy przez $W^2$, a następnie zmniejszając $h$, otrzymujemy (163.1).

**Konsekwencja.** Dla szeregu z CLVIII §2 i każdego $\lambda_0<\lambda<1/2$ mamy
$$
 \liminf_i W^2(M(r_i)-E_{r_i})
 \ge L_\lambda-\max(0,\Psi(\lambda))>0.
$$
Stosujemy (163.1) najpierw przy $\lambda'>\lambda$, potem ciągłość. To wyklucza (119.1) bez ograniczeń w całym tym przedziale. Dokładna wartość różnicy została ustalona w CLVIII dla mniejszego zakresu.
