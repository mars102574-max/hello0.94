import Direct300.Schedule

namespace Direct300.S7541

def slice : Slice := ⟨26085643631, 26088947086, 87794196804, 87805840752, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206466 := by decide +kernel

def plan : Schedule 26085643631 26088947086 87794196804 87805840752 :=
  .leaf slice bounds.1

end Direct300.S7541
