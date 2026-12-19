import Direct300.Schedule

namespace Direct300.S6939

def slice : Slice := ⟨24093431751, 24096747099, 80784539261, 80796183212, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207210 := by decide +kernel

def plan : Schedule 24093431751 24096747099 80784539261 80796183212 :=
  .leaf slice bounds.1

end Direct300.S6939
