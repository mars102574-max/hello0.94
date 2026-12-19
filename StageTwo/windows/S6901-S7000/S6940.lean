import Direct300.Schedule

namespace Direct300.S6940

def slice : Slice := ⟨24096747099, 24100062426, 80796183212, 80807827161, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207208 := by decide +kernel

def plan : Schedule 24096747099 24100062426 80796183212 80807827161 :=
  .leaf slice bounds.1

end Direct300.S6940
