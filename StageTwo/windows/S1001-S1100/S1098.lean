import Direct300.Schedule

namespace Direct300.S1098

def slice : Slice := ⟨4155224055, 4158822536, 12770013148, 12781645118, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224906 := by decide +kernel

def plan : Schedule 4155224055 4158822536 12770013148 12781645118 :=
  .leaf slice bounds.1

end Direct300.S1098
