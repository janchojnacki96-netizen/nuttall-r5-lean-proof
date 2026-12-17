# Alfa CXCIX · trzy modele danych i trzy osobne decyzje

17 grudnia 2026 · [Plan C1](PLAN_ABC_PO_CXCVIII.md) · [Test znaku](ALFA_LXVII.md) · [Zakończenie](ALFA_CCI.md)

Niech $Ih(t)=\int_t^\infty h(u)\,du$, $g_m=I^mf$, $m_f(r)=\min\{m\ge0:SR_r(g_m)\}$. Dla dodatnich sum skończonych z [CLXXX](ALFA_CLXXX.md) przy $0<k\le1$ rozdzielamy trzy pytania.

1. **Decyzja.** Czy na zadanym poziomie $m$ zachodzi (67.1) na całym $t>0$?
2. **Istnienie i znalezienie górnej granicy.** Czy istnieje jakiś poprawny poziom i czy umiemy go wskazać?
3. **Minimum.** Czy umiemy znaleźć pierwszy taki poziom, również przy dokładnym styku z zerem?

| Dostęp do danych | Jeden poziom | Górna granica | Pierwszy poziom |
|---|---|---|---|
| Parametry wymierne, dokładna skończona lista, obiecana dodatniość | [CXCV](ALFA_CXCV.md) rozstrzyga wskazane klasy i poziomy. Ogólniej dostępne są dowody ścisłych znaków na zwartym odcinku i odcięcie ogona. | [CCI](ALFA_CCI.md) i [CCII](ALFA_CCII.md) dają kończące się szukanie przy każdym ustalonym $r$. | Dokładnie, jeśli wszystkie wcześniejsze testy są rozstrzygalne. Bez tego CCII daje przedział. |
| Model dokładnych porównań z [CLXXXI](ALFA_CLXXXI.md), z danymi wystarczającymi do wyboru odcięcia CLXXX | Skończenie wiele porównań, także wartości w zerach wcześniejszych równań i pierwszych współczynników rozwinięć | CCI daje istnienie bez (34.2). | Badać $m=0,1,\ldots$ do pierwszego sukcesu. Algorytm względny wobec wymienionych porównań. |
| Programy zwracające przybliżenia z błędem, bez testu równości | Brak jednej procedury nawet dla $m=0,r=2$ przez [CLXXXII](ALFA_CLXXXII.md). | Istnienie z CCI dla każdej funkcji w klasie. Do efektywnego użycia CCII potrzebne są też dane o dominującym wyrazie i efektywne osłony. | Brak jednej procedury nawet przy obietnicy minimum w $\{0,1\}$. |

**Uzasadnienie rozdzielenia.** Poprawny poziom pozostaje poprawny po całkowaniu. Wynika to ze złożenia jądra $g_m(u+y)$ z jądrem $\mathbf1_{u\ge x}$, którego uporządkowane minory są 0 lub 1 przez odjęcie kolejnych wierszy. Rozwinięcie wyznacznika i całkowanie po uporządkowanych $u$ zachowuje więc wymagany znak. Dla $M>0$ certyfikat minimum składa się z sukcesu przy $M$ i porażki przy $M-1$. Przy $M=0$ wystarczy sukces. Nieznana równość w teście jednego poziomu może zatrzymać szukanie kolejno od zera, choć istnieje wyższy poziom ze ścisłym zapasem.

Przybliżenia dowodzą ujemności w punkcie, gdy wartość jest ściśle ujemna. Zera niższych rozmiarów we wnętrzu wymagają osobnej uwagi w (67.1). Jeśli $SR_r$ zawodzi, istnieje także świadek w pierwotnej definicji, czyli ściśle ujemny podpisany minor wartości w rozdzielonych węzłach. Przez ciągłość można wybrać węzły wymierne. Dlatego porażka jest półrozstrzygalna przy efektywnym obliczaniu wartości $g_m$, nawet jeśli konkretny wyznacznik pochodnych jedynie dotyka zera.

**Wniosek C1.** Bariera z CLXXXII dotyczy reprezentacji danych. Nie dowodzi nierozstrzygalności dla liczb wymiernych. Sama skończona liczba porównań z CLXXXI również nie jest algorytmem na wymiernym wejściu, dopóki nie umiemy wykonać tych porównań.
