import Direct300.Schedule

namespace Direct300.S1097

def slice : Slice := ⟨4151625421, 4155224055, 12758381179, 12770013148, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224915 := by decide +kernel

def plan : Schedule 4151625421 4155224055 12758381179 12770013148 :=
  .leaf slice bounds.1

end Direct300.S1097
