import windows.«S2001-S2100».S2001
import windows.«S2001-S2100».S2002
import windows.«S2001-S2100».S2003
import windows.«S2001-S2100».S2004
import windows.«S2001-S2100».S2005
import windows.«S2001-S2100».S2006
import windows.«S2001-S2100».S2007
import windows.«S2001-S2100».S2008
import windows.«S2001-S2100».S2009
import windows.«S2001-S2100».S2010
import windows.«S2001-S2100».S2011
import windows.«S2001-S2100».S2012
import windows.«S2001-S2100».S2013
import windows.«S2001-S2100».S2014
import windows.«S2001-S2100».S2015
import windows.«S2001-S2100».S2016
import windows.«S2001-S2100».S2017
import windows.«S2001-S2100».S2018
import windows.«S2001-S2100».S2019
import windows.«S2001-S2100».S2020
import windows.«S2001-S2100».S2021
import windows.«S2001-S2100».S2022
import windows.«S2001-S2100».S2023
import windows.«S2001-S2100».S2024
import windows.«S2001-S2100».S2025
import windows.«S2001-S2100».S2026
import windows.«S2001-S2100».S2027
import windows.«S2001-S2100».S2028
import windows.«S2001-S2100».S2029
import windows.«S2001-S2100».S2030
import windows.«S2001-S2100».S2031
import windows.«S2001-S2100».S2032
import windows.«S2001-S2100».S2033
import windows.«S2001-S2100».S2034
import windows.«S2001-S2100».S2035
import windows.«S2001-S2100».S2036
import windows.«S2001-S2100».S2037
import windows.«S2001-S2100».S2038
import windows.«S2001-S2100».S2039
import windows.«S2001-S2100».S2040
import windows.«S2001-S2100».S2041
import windows.«S2001-S2100».S2042
import windows.«S2001-S2100».S2043
import windows.«S2001-S2100».S2044
import windows.«S2001-S2100».S2045
import windows.«S2001-S2100».S2046
import windows.«S2001-S2100».S2047
import windows.«S2001-S2100».S2048
import windows.«S2001-S2100».S2049
import windows.«S2001-S2100».S2050
import windows.«S2001-S2100».S2051
import windows.«S2001-S2100».S2052
import windows.«S2001-S2100».S2053
import windows.«S2001-S2100».S2054
import windows.«S2001-S2100».S2055
import windows.«S2001-S2100».S2056
import windows.«S2001-S2100».S2057
import windows.«S2001-S2100».S2058
import windows.«S2001-S2100».S2059
import windows.«S2001-S2100».S2060
import windows.«S2001-S2100».S2061
import windows.«S2001-S2100».S2062
import windows.«S2001-S2100».S2063
import windows.«S2001-S2100».S2064
import windows.«S2001-S2100».S2065
import windows.«S2001-S2100».S2066
import windows.«S2001-S2100».S2067
import windows.«S2001-S2100».S2068
import windows.«S2001-S2100».S2069
import windows.«S2001-S2100».S2070
import windows.«S2001-S2100».S2071
import windows.«S2001-S2100».S2072
import windows.«S2001-S2100».S2073
import windows.«S2001-S2100».S2074
import windows.«S2001-S2100».S2075
import windows.«S2001-S2100».S2076
import windows.«S2001-S2100».S2077
import windows.«S2001-S2100».S2078
import windows.«S2001-S2100».S2079
import windows.«S2001-S2100».S2080
import windows.«S2001-S2100».S2081
import windows.«S2001-S2100».S2082
import windows.«S2001-S2100».S2083
import windows.«S2001-S2100».S2084
import windows.«S2001-S2100».S2085
import windows.«S2001-S2100».S2086
import windows.«S2001-S2100».S2087
import windows.«S2001-S2100».S2088
import windows.«S2001-S2100».S2089
import windows.«S2001-S2100».S2090
import windows.«S2001-S2100».S2091
import windows.«S2001-S2100».S2092
import windows.«S2001-S2100».S2093
import windows.«S2001-S2100».S2094
import windows.«S2001-S2100».S2095
import windows.«S2001-S2100».S2096
import windows.«S2001-S2100».S2097
import windows.«S2001-S2100».S2098
import windows.«S2001-S2100».S2099
import windows.«S2001-S2100».S2100

namespace Direct300.Proof.G21
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block18 : Solved Direct300.G21.b18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S2001.solved
              (Solved.join S2002.solved S2003.solved))
            (Solved.join
              S2004.solved
              (Solved.join S2005.solved S2006.solved)))
          (Solved.join
            (Solved.join
              S2007.solved
              (Solved.join S2008.solved S2009.solved))
            (Solved.join
              S2010.solved
              (Solved.join S2011.solved S2012.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S2013.solved
              (Solved.join S2014.solved S2015.solved))
            (Solved.join
              S2016.solved
              (Solved.join S2017.solved S2018.solved)))
          (Solved.join
            (Solved.join
              S2019.solved
              (Solved.join S2020.solved S2021.solved))
            (Solved.join
              (Solved.join S2022.solved S2023.solved)
              (Solved.join S2024.solved S2025.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S2026.solved
              (Solved.join S2027.solved S2028.solved))
            (Solved.join
              S2029.solved
              (Solved.join S2030.solved S2031.solved)))
          (Solved.join
            (Solved.join
              S2032.solved
              (Solved.join S2033.solved S2034.solved))
            (Solved.join
              S2035.solved
              (Solved.join S2036.solved S2037.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S2038.solved
              (Solved.join S2039.solved S2040.solved))
            (Solved.join
              S2041.solved
              (Solved.join S2042.solved S2043.solved)))
          (Solved.join
            (Solved.join
              S2044.solved
              (Solved.join S2045.solved S2046.solved))
            (Solved.join
              (Solved.join S2047.solved S2048.solved)
              (Solved.join S2049.solved S2050.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S2051.solved
              (Solved.join S2052.solved S2053.solved))
            (Solved.join
              S2054.solved
              (Solved.join S2055.solved S2056.solved)))
          (Solved.join
            (Solved.join
              S2057.solved
              (Solved.join S2058.solved S2059.solved))
            (Solved.join
              S2060.solved
              (Solved.join S2061.solved S2062.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S2063.solved
              (Solved.join S2064.solved S2065.solved))
            (Solved.join
              S2066.solved
              (Solved.join S2067.solved S2068.solved)))
          (Solved.join
            (Solved.join
              S2069.solved
              (Solved.join S2070.solved S2071.solved))
            (Solved.join
              (Solved.join S2072.solved S2073.solved)
              (Solved.join S2074.solved S2075.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S2076.solved
              (Solved.join S2077.solved S2078.solved))
            (Solved.join
              S2079.solved
              (Solved.join S2080.solved S2081.solved)))
          (Solved.join
            (Solved.join
              S2082.solved
              (Solved.join S2083.solved S2084.solved))
            (Solved.join
              S2085.solved
              (Solved.join S2086.solved S2087.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S2088.solved
              (Solved.join S2089.solved S2090.solved))
            (Solved.join
              S2091.solved
              (Solved.join S2092.solved S2093.solved)))
          (Solved.join
            (Solved.join
              S2094.solved
              (Solved.join S2095.solved S2096.solved))
            (Solved.join
              (Solved.join S2097.solved S2098.solved)
              (Solved.join S2099.solved S2100.solved)))))))

def block18_pages : Pages block18.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S2001.body_pages
              (Pages.join S2002.body_pages S2003.body_pages))
            (Pages.join
              S2004.body_pages
              (Pages.join S2005.body_pages S2006.body_pages)))
          (Pages.join
            (Pages.join
              S2007.body_pages
              (Pages.join S2008.body_pages S2009.body_pages))
            (Pages.join
              S2010.body_pages
              (Pages.join S2011.body_pages S2012.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S2013.body_pages
              (Pages.join S2014.body_pages S2015.body_pages))
            (Pages.join
              S2016.body_pages
              (Pages.join S2017.body_pages S2018.body_pages)))
          (Pages.join
            (Pages.join
              S2019.body_pages
              (Pages.join S2020.body_pages S2021.body_pages))
            (Pages.join
              (Pages.join S2022.body_pages S2023.body_pages)
              (Pages.join S2024.body_pages S2025.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S2026.body_pages
              (Pages.join S2027.body_pages S2028.body_pages))
            (Pages.join
              S2029.body_pages
              (Pages.join S2030.body_pages S2031.body_pages)))
          (Pages.join
            (Pages.join
              S2032.body_pages
              (Pages.join S2033.body_pages S2034.body_pages))
            (Pages.join
              S2035.body_pages
              (Pages.join S2036.body_pages S2037.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S2038.body_pages
              (Pages.join S2039.body_pages S2040.body_pages))
            (Pages.join
              S2041.body_pages
              (Pages.join S2042.body_pages S2043.body_pages)))
          (Pages.join
            (Pages.join
              S2044.body_pages
              (Pages.join S2045.body_pages S2046.body_pages))
            (Pages.join
              (Pages.join S2047.body_pages S2048.body_pages)
              (Pages.join S2049.body_pages S2050.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S2051.body_pages
              (Pages.join S2052.body_pages S2053.body_pages))
            (Pages.join
              S2054.body_pages
              (Pages.join S2055.body_pages S2056.body_pages)))
          (Pages.join
            (Pages.join
              S2057.body_pages
              (Pages.join S2058.body_pages S2059.body_pages))
            (Pages.join
              S2060.body_pages
              (Pages.join S2061.body_pages S2062.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S2063.body_pages
              (Pages.join S2064.body_pages S2065.body_pages))
            (Pages.join
              S2066.body_pages
              (Pages.join S2067.body_pages S2068.body_pages)))
          (Pages.join
            (Pages.join
              S2069.body_pages
              (Pages.join S2070.body_pages S2071.body_pages))
            (Pages.join
              (Pages.join S2072.body_pages S2073.body_pages)
              (Pages.join S2074.body_pages S2075.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S2076.body_pages
              (Pages.join S2077.body_pages S2078.body_pages))
            (Pages.join
              S2079.body_pages
              (Pages.join S2080.body_pages S2081.body_pages)))
          (Pages.join
            (Pages.join
              S2082.body_pages
              (Pages.join S2083.body_pages S2084.body_pages))
            (Pages.join
              S2085.body_pages
              (Pages.join S2086.body_pages S2087.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S2088.body_pages
              (Pages.join S2089.body_pages S2090.body_pages))
            (Pages.join
              S2091.body_pages
              (Pages.join S2092.body_pages S2093.body_pages)))
          (Pages.join
            (Pages.join
              S2094.body_pages
              (Pages.join S2095.body_pages S2096.body_pages))
            (Pages.join
              (Pages.join S2097.body_pages S2098.body_pages)
              (Pages.join S2099.body_pages S2100.body_pages)))))))

end Direct300.Proof.G21
