import Direct300.Schedule

namespace Direct300.S2597

def slice : Slice := ⟨9434155219, 9437617977, 30224630460, 30236275471, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216423 := by decide +kernel

def plan : Schedule 9434155219 9437617977 30224630460 30236275471 :=
  .leaf slice bounds.1

end Direct300.S2597
