import Direct300.Assembly
import Proof.G01
import Proof.G02
import Proof.G03
import Proof.G04
import Proof.G05
import Proof.G06
import Proof.G07
import Proof.G08
import Proof.G09
import Proof.G10
import Proof.G11
import Proof.G12
import Proof.G13
import Proof.G14
import Proof.G15
import Proof.G16
import Proof.G17
import Proof.G18
import Proof.G19
import Proof.G20
import Proof.G21
import Proof.G22
import Proof.G23
import Proof.G24
import Proof.G25
import Proof.G26
import Proof.G27
import Proof.G28
import Proof.G29
import Proof.G30
import Proof.G31
import Proof.G32
import Proof.G33
import Proof.G34
import Proof.G35
import Proof.G36
import Proof.G37
import Proof.G38
import Proof.G39
import Proof.G40
import Proof.G41
import Proof.G42
import Proof.G43
import Proof.G44
import Proof.G45
import Proof.G46
import Proof.G47
import Proof.G48
import Proof.G49
import Proof.G50
import Proof.G51
import Proof.G52
import Proof.G53
import Proof.G54
import Proof.G55
import Proof.G56
import Proof.G57
import Proof.G58
import Proof.G59
import Proof.G60
import Proof.G61
import Proof.G62
import Proof.G63
import Proof.G64
import Proof.G65
import Proof.G66
import Proof.G67
import Proof.G68
import Proof.G69
import Proof.G70
import Proof.G71
import Proof.G72
import Proof.G73
import Proof.G74
import Proof.G75
import Proof.G76
import Proof.G77
import Proof.G78
import Proof.G79
import Proof.G80
import Proof.G81
import Proof.G82
import Proof.G83
import Proof.G84
import Proof.G85
import Proof.G86
import Proof.G87
import Proof.G88
import Proof.G89
import Proof.G90
import Proof.G91
import Proof.G92
import Proof.G93
import Proof.G94

namespace Direct300.Verified
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def part11 : Solved band11 :=
  Proof.G01.block11

def part11_pages : Pages part11.rows :=
  Proof.G01.block11_pages

def part12 : Solved band12 :=
  Proof.G01.block12

def part12_pages : Pages part12.rows :=
  Proof.G01.block12_pages

def part13 : Solved band13 :=
  Proof.G01.block13

def part13_pages : Pages part13.rows :=
  Proof.G01.block13_pages

def part15 : Solved band15 :=
  Proof.G01.block15

def part15_pages : Pages part15.rows :=
  Proof.G01.block15_pages

def part16 : Solved band16 :=
  (Solved.join
    (Solved.join Proof.G01.block16 Proof.G02.block16)
    (Solved.join
      Proof.G03.block16
      (Solved.join Proof.G04.block16 Proof.G05.block16)))

def part16_pages : Pages part16.rows :=
  (Pages.join
    (Pages.join Proof.G01.block16_pages Proof.G02.block16_pages)
    (Pages.join
      Proof.G03.block16_pages
      (Pages.join Proof.G04.block16_pages Proof.G05.block16_pages)))

def part17 : Solved band17 :=
  (Solved.join
    (Solved.join
      (Solved.join Proof.G05.block17 Proof.G06.block17)
      (Solved.join Proof.G07.block17 Proof.G08.block17))
    (Solved.join
      (Solved.join Proof.G09.block17 Proof.G10.block17)
      (Solved.join Proof.G11.block17 Proof.G12.block17)))

def part17_pages : Pages part17.rows :=
  (Pages.join
    (Pages.join
      (Pages.join Proof.G05.block17_pages Proof.G06.block17_pages)
      (Pages.join Proof.G07.block17_pages Proof.G08.block17_pages))
    (Pages.join
      (Pages.join Proof.G09.block17_pages Proof.G10.block17_pages)
      (Pages.join Proof.G11.block17_pages Proof.G12.block17_pages)))

def part18 : Solved band18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join Proof.G12.block18 Proof.G13.block18)
          (Solved.join Proof.G14.block18 Proof.G15.block18))
        (Solved.join
          (Solved.join Proof.G16.block18 Proof.G17.block18)
          (Solved.join Proof.G18.block18 Proof.G19.block18)))
      (Solved.join
        (Solved.join
          (Solved.join Proof.G20.block18 Proof.G21.block18)
          (Solved.join Proof.G22.block18 Proof.G23.block18))
        (Solved.join
          (Solved.join Proof.G24.block18 Proof.G25.block18)
          (Solved.join Proof.G26.block18 Proof.G27.block18))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join Proof.G28.block18 Proof.G29.block18)
          (Solved.join Proof.G30.block18 Proof.G31.block18))
        (Solved.join
          (Solved.join Proof.G32.block18 Proof.G33.block18)
          (Solved.join Proof.G34.block18 Proof.G35.block18)))
      (Solved.join
        (Solved.join
          (Solved.join Proof.G36.block18 Proof.G37.block18)
          (Solved.join Proof.G38.block18 Proof.G39.block18))
        (Solved.join
          (Solved.join Proof.G40.block18 Proof.G41.block18)
          (Solved.join
            Proof.G42.block18
            (Solved.join Proof.G43.block18 Proof.G44.block18))))))

def part18_pages : Pages part18.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join Proof.G12.block18_pages Proof.G13.block18_pages)
          (Pages.join Proof.G14.block18_pages Proof.G15.block18_pages))
        (Pages.join
          (Pages.join Proof.G16.block18_pages Proof.G17.block18_pages)
          (Pages.join Proof.G18.block18_pages Proof.G19.block18_pages)))
      (Pages.join
        (Pages.join
          (Pages.join Proof.G20.block18_pages Proof.G21.block18_pages)
          (Pages.join Proof.G22.block18_pages Proof.G23.block18_pages))
        (Pages.join
          (Pages.join Proof.G24.block18_pages Proof.G25.block18_pages)
          (Pages.join Proof.G26.block18_pages Proof.G27.block18_pages))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join Proof.G28.block18_pages Proof.G29.block18_pages)
          (Pages.join Proof.G30.block18_pages Proof.G31.block18_pages))
        (Pages.join
          (Pages.join Proof.G32.block18_pages Proof.G33.block18_pages)
          (Pages.join Proof.G34.block18_pages Proof.G35.block18_pages)))
      (Pages.join
        (Pages.join
          (Pages.join Proof.G36.block18_pages Proof.G37.block18_pages)
          (Pages.join Proof.G38.block18_pages Proof.G39.block18_pages))
        (Pages.join
          (Pages.join Proof.G40.block18_pages Proof.G41.block18_pages)
          (Pages.join
            Proof.G42.block18_pages
            (Pages.join Proof.G43.block18_pages Proof.G44.block18_pages))))))

def part19 : Solved band19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            Proof.G44.block19
            (Solved.join Proof.G45.block19 Proof.G46.block19))
          (Solved.join
            Proof.G47.block19
            (Solved.join Proof.G48.block19 Proof.G49.block19)))
        (Solved.join
          (Solved.join
            Proof.G50.block19
            (Solved.join Proof.G51.block19 Proof.G52.block19))
          (Solved.join
            Proof.G53.block19
            (Solved.join Proof.G54.block19 Proof.G55.block19))))
      (Solved.join
        (Solved.join
          (Solved.join
            Proof.G56.block19
            (Solved.join Proof.G57.block19 Proof.G58.block19))
          (Solved.join
            Proof.G59.block19
            (Solved.join Proof.G60.block19 Proof.G61.block19)))
        (Solved.join
          (Solved.join
            Proof.G62.block19
            (Solved.join Proof.G63.block19 Proof.G64.block19))
          (Solved.join
            (Solved.join Proof.G65.block19 Proof.G66.block19)
            (Solved.join Proof.G67.block19 Proof.G68.block19)))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            Proof.G69.block19
            (Solved.join Proof.G70.block19 Proof.G71.block19))
          (Solved.join
            Proof.G72.block19
            (Solved.join Proof.G73.block19 Proof.G74.block19)))
        (Solved.join
          (Solved.join
            Proof.G75.block19
            (Solved.join Proof.G76.block19 Proof.G77.block19))
          (Solved.join
            (Solved.join Proof.G78.block19 Proof.G79.block19)
            (Solved.join Proof.G80.block19 Proof.G81.block19))))
      (Solved.join
        (Solved.join
          (Solved.join
            Proof.G82.block19
            (Solved.join Proof.G83.block19 Proof.G84.block19))
          (Solved.join
            Proof.G85.block19
            (Solved.join Proof.G86.block19 Proof.G87.block19)))
        (Solved.join
          (Solved.join
            Proof.G88.block19
            (Solved.join Proof.G89.block19 Proof.G90.block19))
          (Solved.join
            (Solved.join Proof.G91.block19 Proof.G92.block19)
            (Solved.join Proof.G93.block19 Proof.G94.block19))))))

def part19_pages : Pages part19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            Proof.G44.block19_pages
            (Pages.join Proof.G45.block19_pages Proof.G46.block19_pages))
          (Pages.join
            Proof.G47.block19_pages
            (Pages.join Proof.G48.block19_pages Proof.G49.block19_pages)))
        (Pages.join
          (Pages.join
            Proof.G50.block19_pages
            (Pages.join Proof.G51.block19_pages Proof.G52.block19_pages))
          (Pages.join
            Proof.G53.block19_pages
            (Pages.join Proof.G54.block19_pages Proof.G55.block19_pages))))
      (Pages.join
        (Pages.join
          (Pages.join
            Proof.G56.block19_pages
            (Pages.join Proof.G57.block19_pages Proof.G58.block19_pages))
          (Pages.join
            Proof.G59.block19_pages
            (Pages.join Proof.G60.block19_pages Proof.G61.block19_pages)))
        (Pages.join
          (Pages.join
            Proof.G62.block19_pages
            (Pages.join Proof.G63.block19_pages Proof.G64.block19_pages))
          (Pages.join
            (Pages.join Proof.G65.block19_pages Proof.G66.block19_pages)
            (Pages.join Proof.G67.block19_pages Proof.G68.block19_pages)))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            Proof.G69.block19_pages
            (Pages.join Proof.G70.block19_pages Proof.G71.block19_pages))
          (Pages.join
            Proof.G72.block19_pages
            (Pages.join Proof.G73.block19_pages Proof.G74.block19_pages)))
        (Pages.join
          (Pages.join
            Proof.G75.block19_pages
            (Pages.join Proof.G76.block19_pages Proof.G77.block19_pages))
          (Pages.join
            (Pages.join Proof.G78.block19_pages Proof.G79.block19_pages)
            (Pages.join Proof.G80.block19_pages Proof.G81.block19_pages))))
      (Pages.join
        (Pages.join
          (Pages.join
            Proof.G82.block19_pages
            (Pages.join Proof.G83.block19_pages Proof.G84.block19_pages))
          (Pages.join
            Proof.G85.block19_pages
            (Pages.join Proof.G86.block19_pages Proof.G87.block19_pages)))
        (Pages.join
          (Pages.join
            Proof.G88.block19_pages
            (Pages.join Proof.G89.block19_pages Proof.G90.block19_pages))
          (Pages.join
            (Pages.join Proof.G91.block19_pages Proof.G92.block19_pages)
            (Pages.join Proof.G93.block19_pages Proof.G94.block19_pages))))))

def rows : Rows where
  r11 := part11.rows
  r12 := part12.rows
  r13 := part13.rows
  r15 := part15.rows
  r16 := part16.rows
  r17 := part17.rows
  r18 := part18.rows
  r19 := part19.rows

theorem results : Results rows where
  b11 := part11.certificate
  b12 := part12.certificate
  b13 := part13.certificate
  b15 := part15.certificate
  b16 := part16.certificate
  b17 := part17.certificate
  b18 := part18.certificate
  b19 := part19.certificate

theorem complete : Direct300.Fine.Sealed 16384 32200000000 109451924791 rows.p19 :=
  results.complete

#print axioms complete
end Direct300.Verified
