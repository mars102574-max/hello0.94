import Direct300.Schedule

namespace Direct300.S6571

def slice : Slice := ⟨22871952571, 22875275753, 76499565880, 76511209829, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207699 := by decide +kernel

def plan : Schedule 22871952571 22875275753 76499565880 76511209829 :=
  .leaf slice bounds.1

end Direct300.S6571
