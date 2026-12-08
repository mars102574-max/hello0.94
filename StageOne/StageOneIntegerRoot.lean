import JoinBatchA00001A01000
import JoinBatchA01001A02000
import JoinBatchA02001A03000
import JoinBatchA03001A04000
import JoinBatchA04001A05000
import JoinBatchA05001A06000
import JoinBatchA06001A07000
import JoinBatchA07001A08000
import JoinBatchA08001A09000
import JoinBatchA09001A10000
import JoinBatchA10001A11000
import JoinBatchA11001A12000
import JoinBatchA12001A13000
import JoinBatchA13001A14000
import JoinBatchA14001A15000
import JoinBatchA15001A16000
import JoinBatchA16001A17000
import JoinBatchA17001A18000
import JoinBatchA18001A19000
import JoinBatchA19001A20000
import JoinBatchA20001A21000
import JoinBatchA21001A22000
import JoinBatchA22001A23000
import JoinBatchA23001A24000
import JoinBatchA24001A25000

namespace Hello094.StageOneResult
open Buthe.StageOne PsiSlice

theorem joined : Goal 11 10000001 ⟨2204515736289791, 2204516388160375⟩ ⟨2814338220195111398636, 2814338821725118741851⟩ :=
(Hello094.ScanAssembly.join 11 4800006 10000001 rfl rfl
  (Hello094.ScanAssembly.join 11 2400008 4800006 rfl rfl
  (Hello094.ScanAssembly.join 11 1200009 2400008 rfl rfl
  (Hello094.ScanAssembly.join 11 400010 1200009 rfl rfl
  Hello094.JoinBatchA00001A01000.joined
  (Hello094.ScanAssembly.join 400010 800010 1200009 rfl rfl
  Hello094.JoinBatchA01001A02000.joined
  Hello094.JoinBatchA02001A03000.joined))
  (Hello094.ScanAssembly.join 1200009 1600009 2400008 rfl rfl
  Hello094.JoinBatchA03001A04000.joined
  (Hello094.ScanAssembly.join 1600009 2000009 2400008 rfl rfl
  Hello094.JoinBatchA04001A05000.joined
  Hello094.JoinBatchA05001A06000.joined)))
  (Hello094.ScanAssembly.join 2400008 3600007 4800006 rfl rfl
  (Hello094.ScanAssembly.join 2400008 2800008 3600007 rfl rfl
  Hello094.JoinBatchA06001A07000.joined
  (Hello094.ScanAssembly.join 2800008 3200007 3600007 rfl rfl
  Hello094.JoinBatchA07001A08000.joined
  Hello094.JoinBatchA08001A09000.joined))
  (Hello094.ScanAssembly.join 3600007 4000007 4800006 rfl rfl
  Hello094.JoinBatchA09001A10000.joined
  (Hello094.ScanAssembly.join 4000007 4400006 4800006 rfl rfl
  Hello094.JoinBatchA10001A11000.joined
  Hello094.JoinBatchA11001A12000.joined))))
  (Hello094.ScanAssembly.join 4800006 7200003 10000001 rfl rfl
  (Hello094.ScanAssembly.join 4800006 6000005 7200003 rfl rfl
  (Hello094.ScanAssembly.join 4800006 5200005 6000005 rfl rfl
  Hello094.JoinBatchA12001A13000.joined
  (Hello094.ScanAssembly.join 5200005 5600005 6000005 rfl rfl
  Hello094.JoinBatchA13001A14000.joined
  Hello094.JoinBatchA14001A15000.joined))
  (Hello094.ScanAssembly.join 6000005 6400004 7200003 rfl rfl
  Hello094.JoinBatchA15001A16000.joined
  (Hello094.ScanAssembly.join 6400004 6800004 7200003 rfl rfl
  Hello094.JoinBatchA16001A17000.joined
  Hello094.JoinBatchA17001A18000.joined)))
  (Hello094.ScanAssembly.join 7200003 8400002 10000001 rfl rfl
  (Hello094.ScanAssembly.join 7200003 7600003 8400002 rfl rfl
  Hello094.JoinBatchA18001A19000.joined
  (Hello094.ScanAssembly.join 7600003 8000003 8400002 rfl rfl
  Hello094.JoinBatchA19001A20000.joined
  Hello094.JoinBatchA20001A21000.joined))
  (Hello094.ScanAssembly.join 8400002 9200001 10000001 rfl rfl
  (Hello094.ScanAssembly.join 8400002 8800002 9200001 rfl rfl
  Hello094.JoinBatchA21001A22000.joined
  Hello094.JoinBatchA22001A23000.joined)
  (Hello094.ScanAssembly.join 9200001 9600001 10000001 rfl rfl
  Hello094.JoinBatchA23001A24000.joined
  Hello094.JoinBatchA24001A25000.joined)))))

/-- Final prefix and both fixed-point endpoint tests at every owned integer. -/
theorem integerEndpoints :
    prefixSum 10000000 = ⟨2814338220195111398636, 2814338821725118741851⟩ ∧
    ∀ n : Nat, 10 < n → n ≤ 10000000 →
    endpointsOK (prefixSum n) n (10^7) = true := by
  apply Hello094.ScanAssembly.fromPrefix (start := 10) (len := 9999990)
  rw [Hello094.BatchA00001A01000.A00001.2]
  exact joined

end Hello094.StageOneResult

#print axioms Hello094.StageOneResult.joined
#print axioms Hello094.StageOneResult.integerEndpoints
