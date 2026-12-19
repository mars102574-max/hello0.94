import Direct300.Schedule

namespace Direct300.S2698

def slice : Slice := ⟨9783594206, 9787051015, 31400776412, 31412421421, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216051 := by decide +kernel

def plan : Schedule 9783594206 9787051015 31400776412 31412421421 :=
  .leaf slice bounds.1

end Direct300.S2698
