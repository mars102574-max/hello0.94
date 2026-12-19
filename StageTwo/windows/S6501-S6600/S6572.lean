import Direct300.Schedule

namespace Direct300.S6572

def slice : Slice := ⟨22875275753, 22878598913, 76511209829, 76522853779, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207698 := by decide +kernel

def plan : Schedule 22875275753 22878598913 76511209829 76522853779 :=
  .leaf slice bounds.1

end Direct300.S6572
