import Direct300.Schedule

namespace Direct300.S2545

def slice : Slice := ⟨9254008338, 9257474257, 29619089971, 29630734979, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216620 := by decide +kernel

def plan : Schedule 9254008338 9257474257 29619089971 29630734979 :=
  .leaf slice bounds.1

end Direct300.S2545
