import Direct300.Schedule

namespace Direct300.S5692

def slice : Slice := ⟨19941951942, 19945295945, 66264534351, 66276178302, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209001 := by decide +kernel

def plan : Schedule 19941951942 19945295945 66264534351 66276178302 :=
  .leaf slice bounds.1

end Direct300.S5692
