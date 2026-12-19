import Direct300.Schedule

namespace Direct300.S1947

def slice : Slice := ⟨7169302530, 7172810859, 22655374331, 22667019340, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219271 := by decide +kernel

def plan : Schedule 7169302530 7172810859 22655374331 22667019340 :=
  .leaf slice bounds.1

end Direct300.S1947
