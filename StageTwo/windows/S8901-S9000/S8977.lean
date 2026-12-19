import Direct300.Schedule

namespace Direct300.S8977

def slice : Slice := ⟨30811164242, 30814443050, 104514908150, 104526552099, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204926 := by decide +kernel

def plan : Schedule 30811164242 30814443050 104514908150 104526552099 :=
  .leaf slice bounds.1

end Direct300.S8977
