import Direct300.Schedule

namespace Direct300.S1914

def slice : Slice := ⟨7053481211, 7056992281, 22271089022, 22282734031, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219442 := by decide +kernel

def plan : Schedule 7053481211 7056992281 22271089022 22282734031 :=
  .leaf slice bounds.1

end Direct300.S1914
