import Direct300.Schedule

namespace Direct300.S1411

def slice : Slice := ⟨5275601588, 5279162267, 16413649279, 16425294288, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222543 := by decide +kernel

def plan : Schedule 5275601588 5279162267 16413649279 16425294288 :=
  .leaf slice bounds.1

end Direct300.S1411
