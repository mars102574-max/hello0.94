import Direct300.Schedule

namespace Direct300.S6931

def slice : Slice := ⟨24066908225, 24070223739, 80691387664, 80703031617, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207220 := by decide +kernel

def plan : Schedule 24066908225 24070223739 80691387664 80703031617 :=
  .leaf slice bounds.1

end Direct300.S6931
