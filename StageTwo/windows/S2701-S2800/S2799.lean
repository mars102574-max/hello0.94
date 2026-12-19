import Direct300.Schedule

namespace Direct300.S2799

def slice : Slice := ⟨10132444381, 10135895478, 32576922365, 32588567374, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215694 := by decide +kernel

def plan : Schedule 10132444381 10135895478 32576922365 32588567374 :=
  .leaf slice bounds.1

end Direct300.S2799
