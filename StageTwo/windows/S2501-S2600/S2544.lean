import Direct300.Schedule

namespace Direct300.S2544

def slice : Slice := ⟨9250542357, 9254008338, 29607444962, 29619089971, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216624 := by decide +kernel

def plan : Schedule 9250542357 9254008338 29607444962 29619089971 :=
  .leaf slice bounds.1

end Direct300.S2544
