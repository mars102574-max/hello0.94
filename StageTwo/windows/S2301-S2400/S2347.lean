import Direct300.Schedule

namespace Direct300.S2347

def slice : Slice := ⟨8566509358, 8569987996, 27313378103, 27325023115, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217415 := by decide +kernel

def plan : Schedule 8566509358 8569987996 27313378103 27325023115 :=
  .leaf slice bounds.1

end Direct300.S2347
