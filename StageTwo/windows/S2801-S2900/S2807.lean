import Direct300.Schedule

namespace Direct300.S2807

def slice : Slice := ⟨10160051608, 10163502262, 32670082440, 32681727449, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215666 := by decide +kernel

def plan : Schedule 10160051608 10163502262 32670082440 32681727449 :=
  .leaf slice bounds.1

end Direct300.S2807
