import Direct300.Schedule

namespace Direct300.S0164

def slice : Slice := ⟨681853363, 685808424, 1899371502, 1911020014, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 247192 := by decide +kernel

def plan : Schedule 681853363 685808424 1899371502 1911020014 :=
  .leaf slice bounds.1

end Direct300.S0164
