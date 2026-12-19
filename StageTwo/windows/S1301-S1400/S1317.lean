import Direct300.Schedule

namespace Direct300.S1317

def slice : Slice := ⟨4940362549, 4943934637, 15319018393, 15330663402, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223256 := by decide +kernel

def plan : Schedule 4940362549 4943934637 15319018393 15330663402 :=
  .leaf slice bounds.1

end Direct300.S1317
