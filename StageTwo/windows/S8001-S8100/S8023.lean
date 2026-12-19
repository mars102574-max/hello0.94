import Direct300.Schedule

namespace Direct300.S8023

def slice : Slice := ⟨27675768539, 27679063192, 93406580418, 93418224366, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205916 := by decide +kernel

def plan : Schedule 27675768539 27679063192 93406580418 93418224366 :=
  .leaf slice bounds.1

end Direct300.S8023
