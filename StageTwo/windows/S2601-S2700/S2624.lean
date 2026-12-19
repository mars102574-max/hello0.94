import Direct300.Schedule

namespace Direct300.S2624

def slice : Slice := ⟨9527628642, 9531089785, 30539045715, 30550690724, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216322 := by decide +kernel

def plan : Schedule 9527628642 9531089785 30539045715 30550690724 :=
  .leaf slice bounds.1

end Direct300.S2624
