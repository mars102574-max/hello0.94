import Direct300.Schedule

namespace Direct300.S8824

def slice : Slice := ⟨30309321239, 30312602462, 102733383892, 102745027841, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205077 := by decide +kernel

def plan : Schedule 30309321239 30312602462 102733383892 102745027841 :=
  .leaf slice bounds.1

end Direct300.S8824
