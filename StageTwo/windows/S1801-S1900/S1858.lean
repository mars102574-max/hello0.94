import Direct300.Schedule

namespace Direct300.S1858

def slice : Slice := ⟨6856725996, 6860241838, 21618968493, 21630613502, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219741 := by decide +kernel

def plan : Schedule 6856725996 6860241838 21618968493 21630613502 :=
  .leaf slice bounds.1

end Direct300.S1858
