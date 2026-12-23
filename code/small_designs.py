"""Execute all finite tests without reading the workbooks."""
from aggregation import test
from order_audit import directional,certificates
from audit_certificates import cases
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    test()
    directional()
    certificates()
    cases()
