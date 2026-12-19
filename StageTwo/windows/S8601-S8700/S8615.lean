import Direct300.Schedule

namespace Direct300.S8615

def slice : Slice := ⟨29623193034, 29626477630, 100299798464, 100311442414, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205288 := by decide +kernel

def plan : Schedule 29623193034 29626477630 100299798464 100311442414 :=
  .leaf slice bounds.1

end Direct300.S8615
