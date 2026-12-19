import Direct300.Schedule

namespace Direct300.S8704

def slice : Slice := ⟨29915458267, 29918741416, 101336109960, 101347753910, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205197 := by decide +kernel

def plan : Schedule 29915458267 29918741416 101336109960 101347753910 :=
  .leaf slice bounds.1

end Direct300.S8704
