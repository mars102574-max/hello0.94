import Direct300.Schedule

namespace Direct300.S8912

def slice : Slice := ⟨30598008085, 30601287914, 103758051438, 103769695388, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204990 := by decide +kernel

def plan : Schedule 30598008085 30601287914 103758051438 103769695388 :=
  .leaf slice bounds.1

end Direct300.S8912
